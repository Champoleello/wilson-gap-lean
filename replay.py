#!/usr/bin/env python3
"""Replay with pinned sources. Python 3.10+, Lean/Lake 4.32.0 and Git."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from restore_inputs import ROOT, LOCK, digest, prepare, require

LEAN = ROOT / 'lean'
META = ROOT / 'metadata'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
VERSION = '8c9756b28d64dab099da31a4c09229a9e6a2ef35'
AX = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
MOD = re.compile(r'[A-Za-z][A-Za-z0-9_]*')
UNSAFE = re.compile(r'\b(?:sorry|admit|axiom|unsafe|opaque|native_decide|implemented_by|extern|run_cmd|elab|macro|initialize)\b|debug\.|#eval|#guard_msgs')
def check_files():
    names = set()
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        h, name = line.split('  ', 1)
        p = ROOT/name
        require(not p.is_symlink() and p.resolve().is_relative_to(ROOT) and name not in names,
                'Unexpected path: '+name)
        require(p.is_file() and digest(p) == h, 'Digest mismatch: '+name)
        names.add(name)
    found = set()
    for folder, dirs, files in os.walk(ROOT):
        rel = Path(folder).relative_to(ROOT)
        dirs[:] = [d for d in dirs if d != '__pycache__' and (rel.parts or d not in ('.replay', '.git'))]
        for d in dirs:
            require(not (Path(folder)/d).is_symlink(), 'Symlinked directory: '+d)
        for f in files:
            if f == '.DS_Store' or (not rel.parts and f == 'SHA256SUMS'):
                continue
            found.add((rel / f).as_posix())
    require(names == found, 'Added/missing files: '+str(sorted(names ^ found)[:3]))
    print(f'Integrity: {len(names)} files. External revisions: {len(LOCK)}',flush=True)

def code(p):
    # Supplemental lexical check, not a parser or a trusted proof checker.
    return re.sub(r'/\-.*?\-/|--[^\n]*', ' ', p.read_text(encoding='utf-8'), flags=re.S)

def closure(g, targets):
    todo, done = list(targets), set()
    while todo:
        n = todo.pop()
        if n in done:
            continue
        require(n in g, f'Missing module: {n}')
        done.add(n)
        todo.extend(g[n] - done)
    return done

def read_graph():
    files = {f.stem:f for f in LEAN.glob('*.lean')}
    g, ext, counts = {}, {}, {}
    for n,p in files.items():
        s = code(p)
        require(MOD.fullmatch(n), f'Invalid module name: {n}')
        bad = UNSAFE.search(s)
        require(not bad, f'Source needs inspection: {n} {bad}')
        deps = set(re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',s,re.M))
        require(len(deps) == len(re.findall(r'^import\s',s,re.M)), 'Unexpected import syntax: '+n)
        g[n], ext[n] = deps & files.keys(), deps - files.keys()
        badimp = {x for x in ext[n] if not x.startswith(('Mathlib.', 'YM.')) and
                  x not in {'ConcreteSU2','PublicWilson','WilsonBridge'}}
        require(not badimp, f'Unexpected external import: {badimp}')
        counts[n] = len(re.findall(r'^#print axioms ',s,re.M))
    ref = {}
    for line in (META/'baseline.tsv').read_text(encoding='utf-8').splitlines():
        n,h,_ = line.split('\t',2)
        ref[n] = h
    base = closure(g, ['ConditionalActorEndpoint'])
    require(len(ref)==167 and set(ref)==base, 'Changed 167-module baseline closure')
    require(sum(counts[n] for n in base)==478,'Changed baseline query count')
    for n,h in ref.items():
        require(h == digest(files[n]), 'Baseline digest mismatch: '+n)
    print(f'Graph: {len(g)} modules, {sum(counts.values())} queries. Base: 167/167, 478 queries.',flush=True)
    for n in files:
        require(n not in closure(g,g[n]), 'Cyclic import: '+n)
    require(len(g)==237 and sum(counts.values())==771, 'Unexpected graph')
    require(closure(g, ['WindowSU2','GibbsSU2','MixingSU2','MixingOpposite']) == set(g), 'Unused module')
    return g, ext, counts

def inspect_output(n, out, expected):
    require(not re.search(r'declaration uses .sorry.|sorryAx|^.*?error(?:\(|:)',out,re.M),f'Fatal diagnostic: {n}')
    rows = [(m[1],sorted({s.strip() for s in m[2].split(',') if s.strip()}))
            for m in AX.finditer(out)]
    rows.extend((m[1],[]) for m in EMPTY.finditer(out))
    require(len(rows) == expected, f'{n}: {len(rows)}/{expected} axiom queries')
    for thm, axioms in rows:
        require(set(axioms) <= ALLOWED, f'{thm}: unexpected axioms {axioms}')
    return rows

def select(mode,g):
    if mode=='base':
        return closure(g,['ConditionalActorEndpoint'])
    if mode=='core':
        return closure(g,['FundamentalSU2'])
    if mode=='su2':
        return closure(g,['SU2Endpoint'])
    return set(g)

def kernel_run(ym, env, dst, graph, mode, old):
    """Use one Lean process to recheck reachable P1 proofs over the pinned libraries."""
    entries = {'ConditionalActorEndpoint': ['Packet5.ConditionalEndpoint.everyActorOpenBand_of_mcircleAlong',
                                  'Packet5.ConditionalEndpoint.everyActorEndpoint_of_mcircleAlong'],
     'FundamentalSU2': ['Fundamental.everyPhase'],
     'FundamentalBox': ['Fundamental.finite_positive', 'Fundamental.obstruction'],
     'FiniteSeedGap': ['FiniteSeed.witnessBox'],
     'MixingOpposite': ['Mixing.evaluate'],
     'MixingCriterion': ['Mixing.hellinger',
                         'Mixing.sufficient',
                         'Mixing.necessary',
                         'Mixing.ratio',
                         'Mixing.finite_test',
                         'Mixing.iff_uniform',
                         'Mixing.iff_recurrent'],
     'MixingSU2': ['SU2.mixing_iff', 'SU2.selected_mixing', 'SU2.all_late_mixing', 'SU2.open_problem'],
     'FractionLarge': ['Fraction.large18', 'Fraction.bound', 'Fraction.cert20', 'Fraction.cert500'],
     'FractionEndpoint': ['Fraction.gap18', 'Fraction.gap44', 'Fraction.gap_original'],
     'TraceDecay': ['ProbeGap.low_null', 'ProbeGap.slope'],
     'PhysicalFloor': ['ProbeGap.physical_floor'],
     'FixedScales': ['Saturation.all_larger', 'Saturation.uniform_tail', 'Saturation.recurrent_tail'],
     'FixedCriterion': ['Saturation.integer_uniform',
                        'Saturation.integer_recurrent',
                        'Saturation.escape_iff'],
     'FractionSU2': ['SU2.sees',
                     'SU2.floor18',
                     'SU2.everyPhase18',
                     'SU2.faster',
                     'SU2.gain',
                     'SU2.selected18',
                     'SU2.physical_reduction'],
     'FixedSU2': ['SU2.one_integer', 'SU2.all_late_integer', 'SU2.alternative'],
     'CofinalEndpoint': ['Exchange.directional_defect',
                         'Exchange.threshold44',
                         'Rows.gap_of_hits',
                         'Rows.gap_of_certificate_hits',
                         'Rows.gap_of_certificate'],
     'ScheduleBudget': ['ScheduleBudget.beyond', 'ScheduleBudget.at_cutoff'],
     'CenterEscape': ['Center.fixed_box',
                      'Center.fixed_X',
                      'Center.fixed_defect',
                      'Center.escape',
                      'Center.log_lower'],
     'CenterMatrices': ['Center.defining_minus', 'Center.minus_central'],
     'CenterSU2': ['SU2.finite_obstruction', 'SU2.escape', 'SU2.original_witness_diverges'],
     'GibbsCriterion': ['Gibbs.wilson_bracket',
                        'Gibbs.wilson_width',
                        'Gibbs.wilson_strict',
                        'Gibbs.exists_cap_iff',
                        'Gibbs.exists_often_iff',
                        'Gibbs.positive_example'],
     'RateEndpoint': ['Rate.improved', 'Rate.improved44', 'Rate.comparison', 'Rows.gap_of_trace'],
     'RateSU2': ['SU2.improved', 'SU2.improved44', 'SU2.concrete_reduction'],
     'GibbsSU2': ['SU2.finite_positive', 'SU2.everyPhase_grid', 'SU2.selected_grid'],
     'SU2Endpoint': ['SU2.gauge_eq', 'SU2.everyPhase', 'SU2.context_exists', 'SU2.example_at_full_order'],
     'WindowSU2': ['Window.close_gap',
                   'Window.exact_log_gap',
                   'Window.exact_prescribed',
                   'Window.slope_mono',
                   'Window.ceiling',
                   'Window.lower',
                   'Window.at_period',
                   'Window.log_cost',
                   'Window.power_le',
                   'Window.late',
                   'Window.log_gap',
                   'Window.log_prescribed',
                   'Window.log_cost_small',
                   'Window.scalar',
                   'Window.compare',
                   'SU2.barrier',
                   'SU2.log_late',
                   'SU2.log_selected',
                   'SU2.slice_late',
                   'SU2.slice_selected',
                   'SU2.logarithmic_reduction',
                   'Window.slice_lower',
                   'Window.both_lower',
                   'Window.to_log',
                   'Window.slice_gap',
                   'Window.start',
                   'Window.absorb',
                   'Window.transfer',
                   'Window.gaps'],
     'MixingResidual': ['Mixing.captured_bounds', 'Mixing.sandwich']}
    if mode=='kernel-base':
        entries = {'ConditionalActorEndpoint':entries['ConditionalActorEndpoint']}
    if mode=='kernel-core':
        entries = {k:entries[k] for k in ('ConditionalActorEndpoint','FundamentalSU2')}
    active = closure(graph,entries)
    for n in active:
        require((old/(n+'.olean')).is_file(),'Missing object: '+n)
    roots = ['YangMills.PurityGap.'+n for names in entries.values() for n in names]
    def names(ns):
        return '#['+', '.join(chr(96)+n for n in ns)+']'
    driver = dst/(mode.replace('-','_')+'_check.lean')
    driver.write_text(''.join(f'import {n}\n' for n in entries)+(ROOT/'kernel.lean').read_text(encoding='utf-8')
        +'\nrun_cmd P1Replay.kernelCheck '+names(sorted(graph))+' '+names(roots)+'\n',encoding='utf-8')
    env['LEAN_PATH']=str(old)+os.pathsep+env['LEAN_PATH']
    proc=subprocess.run(['lean','-j1',driver.name],cwd=dst,env=env,stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,text=True)
    (dst/(mode+'.log')).write_text(proc.stdout,encoding='utf-8')
    print(proc.stdout,flush=True)
    require(proc.returncode==0 and proc.stdout.count('P1_KERNEL_PASS ')==1
            and proc.stdout.count('P1_AXIOMS ')==len(roots),'Incomplete kernel replay')
    print('Checked proof terms in local objects over precompiled external libraries.')


def run(args):
    check_files()
    graph, ext, counts = read_graph()
    if args.mode == 'check':
        print('Static checks OK. Lean was not run.')
        return
    dst = args.work.resolve()
    require(not dst.is_relative_to(ROOT) or dst.is_relative_to(ROOT/'.replay'),
            'Use .replay or a work directory outside this distribution.')
    require(not args.objects or args.mode.startswith('kernel'), '--objects requires a kernel mode.')
    dst.mkdir(parents=True,exist_ok=True)
    ym = args.upstream.resolve() if args.upstream else dst/'YM'
    prepare(ym, existing=bool(args.upstream))
    if args.mode == 'prepare':
        print('Sources checked. Lean was not run.')
        return
    env = os.environ.copy()
    for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_TOOLCHAIN','LEAN_OPTS','ELAN_TOOLCHAIN']:
        env.pop(key,None)
    if args.bin:
        bdir = args.bin.resolve()
        require(all((bdir/n).is_file() for n in ('lean','lake')), 'Incomplete --bin directory')
        env['PATH']=str(bdir)+os.pathsep+env.get('PATH','')
    else:
        env['ELAN_TOOLCHAIN']=(ROOT/'lean-toolchain').read_text(encoding='ascii').strip()
    env['LEAN_NUM_THREADS']=str(args.threads)
    def lake(*opts, capture=False):
        cmd = ['lake',*opts]
        if capture:
            return subprocess.check_output(cmd,cwd=ym,env=env,text=True).strip()
        subprocess.run(cmd,cwd=ym,env=env,check=True)
    version=subprocess.check_output(['lean','--version'],cwd=ym,env=env,text=True).strip()
    require('version 4.32.0,' in version and VERSION in version, 'Unexpected Lean version: '+version)
    require('8c9756b' in lake('--version',capture=True), 'Unexpected Lake version')
    print(version,flush=True)
    family = args.mode.removeprefix('kernel-')
    targets = select(family,graph)
    imports = sorted({x for n in targets for x in ext[n]})
    build_deps = args.mode != 'quick' and not args.mode.startswith('kernel')
    if not args.upstream and not args.no_cache and build_deps:
        env.setdefault('MATHLIB_CACHE_DIR',str(dst/'mathlib-cache'))
        lake('exe','cache','get')
    if build_deps:
        lake('build', *['+'+x+':olean' for x in imports])
    lp = lake('env','printenv','LEAN_PATH',capture=True).split(os.pathsep)
    paths = [str((ym/i).resolve()) for i in lp if i]
    for m in imports:
        require(any((Path(p)/Path(*m.split('.')).with_suffix('.olean')).is_file() for p in paths),
                f'Missing prerequisite: {m}')
    env['LEAN_NUM_THREADS']='1'
    cache = dst/family if family in ('base','core','su2') else dst
    if args.mode.startswith('kernel') and not (cache/'obj').is_dir():
        cache = dst
    cache.mkdir(parents=True,exist_ok=True)
    obj = cache/'obj'
    logs = cache/'logs'
    if args.mode.startswith('kernel'):
        env['LEAN_PATH']=os.pathsep.join(paths)
        kernel_run(ym,env,dst,graph,args.mode,args.objects.resolve() if args.objects else obj)
        return
    state = dst/'status.json'
    if args.mode == 'quick':
        require(state.is_file(),'Run full first in the same work directory.')
        info = json.loads(state.read_text(encoding='utf-8'))
        require(info['mode']=='full' and set(info['modules'])==targets,'Incomplete full build')
        require(info['lean']==version and info['ym']==str(ym), 'Build environment changed')
        for n in targets:
            rec = info['modules'][n]
            require(digest(LEAN/(n+'.lean'))==rec['source'] and digest(obj/(n+'.olean'))==rec['object'],
                    'Changed cache: '+n)
        targets = {n for n in targets if n in {'ConditionalEndpoint','ConditionalActorEndpoint'} or
                   n not in closure(graph,['ConditionalActorEndpoint'])}
        fallback = [str(obj)]
        obj,logs = dst/'quick-obj',dst/'quick-logs'
    else:
        fallback=[]
    # Fresh output directories per pass. Do not remove any user files.
    for p in [obj,logs]:
        if p.exists():
            require(not p.is_symlink() and p.is_dir(), 'Invalid destination: '+str(p))
            p.rename(p.with_name(p.name+'-'+str(time.time_ns())))
        p.mkdir()
    env['LEAN_PATH']=os.pathsep.join([str(obj),*fallback,*paths])
    info = dict(lean=version,ym=str(ym),mode=args.mode,modules={})
    def build(n):
        source=LEAN/(n+'.lean')
        o=obj/(n+'.olean')
        t=time.monotonic()
        result=subprocess.run(['lean','-j1','-o',str(o),source.name],cwd=LEAN,env=env,text=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=result.stdout
        (logs/(n+'.log')).write_text(output,encoding='utf-8')
        require(result.returncode==0 and o.is_file(),f'{n}: build error, see {logs/(n+".log")}\n'+output[-1500:])
        axioms=inspect_output(n,output,counts[n])
        return dict(source=digest(source),object=digest(o),queries=axioms,
                    warnings=len(re.findall(r'warning(?:\(|:)',output)),seconds=round(time.monotonic()-t,2))
    todo=set(targets)
    active={}
    done=info['modules']
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        while todo or active:
            ready=sorted(n for n in todo if (graph[n]&targets)<=done.keys())
            for n in ready[:args.jobs-len(active)]:
                active[pool.submit(build,n)]=n
                todo.remove(n)
            require(active,'Import cycle')
            finished,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
            for fut in finished:
                n=active.pop(fut)
                done[n]=fut.result()
                print(f'[{len(done)}/{len(targets)}] {n} {done[n]["seconds"]}s',flush=True)
    query_count=sum(len(r['queries']) for r in done.values())
    require(query_count==sum(counts[n] for n in targets), 'Changed #print axioms count')
    filename = state if args.mode=='full' else dst/(args.mode+'-status.json')
    filename.write_text(json.dumps(info,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    if args.mode=='quick':
        same = json.loads(state.read_text(encoding='utf-8'))['modules']
        mismatch = [n for n in done if same[n]['object'] != done[n]['object'] or
                    sorted(same[n]['queries']) != sorted([list(x) for x in done[n]['queries']])]
        require(not mismatch, 'Short build differs from full: '+str(sorted(mismatch)))
        print('All recompiled objects and axiom queries match the full build.')
        print('Short replay uses existing compiled dependencies.')
    print(f'PASS {args.mode}: {len(done)} modules recompiled, {query_count} queries, '
          f'{sum(r["warnings"] for r in done.values())} warnings. Logs in {logs}')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['check','prepare','base','core','su2','full','quick','kernel-base','kernel-core','kernel'],
                        nargs='?',default='full')
    parser.add_argument('--work',type=Path,default=ROOT/'.replay')
    parser.add_argument('--upstream',type=Path,help='Existing pinned YM Git checkout including Lake packages')
    parser.add_argument('--objects',type=Path,help='P1 objects for kernel modes only')
    parser.add_argument('--bin',type=Path,help='Directory containing lean and lake')
    parser.add_argument('--threads',type=int,default=2,choices=range(1,65))
    parser.add_argument('--jobs',type=int,default=2,choices=range(1,33))
    parser.add_argument('--no-cache',action='store_true',help='No Mathlib cache download')
    try:
        run(parser.parse_args())
    except (OSError,ValueError,RuntimeError,KeyError,subprocess.CalledProcessError) as e:
        print('FAIL:',e,file=sys.stderr)
        return 1
    return 0
if __name__ == '__main__':
    sys.exit(main())
