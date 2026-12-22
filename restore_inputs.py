"""Restore locked Git snapshots or check the supplied checkout."""
import hashlib, os, re
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = Path(os.environ.get('WILSON_PACKS', ROOT/'sources')).resolve()
LOCK = json.loads((ROOT / 'metadata/sources.json').read_text(encoding='utf-8'))

def digest(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()

def require(test, message):
    if not test:
        raise RuntimeError(message)

def git(p, *args, **kw):
    return subprocess.check_output(['git', '-c', 'core.autocrlf=false', *args],
                                   cwd=p, **kw).decode().strip()

def verify_checkout(p, name):
    rev = LOCK[name]['commit']
    require(git(p, 'rev-parse', 'HEAD') == rev, f'{name}: wrong revision')
    require(not git(p, 'status', '--porcelain', '--untracked-files=no'), f'{name}: modified tracked files')
    tracked = set(git(p, '-c', 'core.quotePath=false', 'ls-files').splitlines())
    extra = {f.relative_to(p).as_posix() for f in p.glob('*.lean') if f.name not in tracked}
    if name == 'YM':
        extra.update(f.relative_to(p).as_posix() for f in (p/'YM').rglob('*.lean')
                     if f.relative_to(p).as_posix() not in tracked)
    require(not extra, f'{name}: untracked modules {sorted(extra)[:3]}')

def restore_one(p, name):
    if p.exists():
        verify_checkout(p, name)
        return
    spec = LOCK[name]
    rev=spec['commit']
    require(re.fullmatch(r'[0-9a-f]{40}',rev) and
            re.fullmatch(r'https://github[.]com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+',spec['url']),
            f'Invalid pin: {name}')
    p.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=p.parent) as tmp:
        stage = Path(tmp)/'tree'
        stage.mkdir()
        git(stage, 'init', '-q')
        git(stage, 'remote', 'add', 'origin', spec['url'])
        src=SOURCES/(name+'.pack')
        require(digest(src)==spec['sha256'], f'Bad pack: {name}')
        with src.open('rb') as f:
            git(stage, 'index-pack', '--stdin', stdin=f)
        (stage/'.git/shallow').write_text(rev+'\n', encoding='ascii')
        git(stage, 'checkout', '--quiet', '--detach', rev)
        git(stage, 'fsck', '--no-dangling', '--no-reflogs')
        verify_checkout(stage, name)
        stage.rename(p)
    print(f'{name} {rev} OK', flush=True)

def prepare(ym, existing=False):
    for name in LOCK:
        p = ym if name == 'YM' else ym/'.lake/packages'/name
        if existing:
            verify_checkout(p, name)
        else:
            restore_one(p, name)
    require((ym/'lake-manifest.json').read_bytes() ==
            (ROOT/'metadata/upstream-lake-manifest.json').read_bytes(), 'Unexpected Lake manifest')
    require((ym/'lean-toolchain').read_bytes() == (ROOT/'lean-toolchain').read_bytes(),
            'Toolchain mismatch')
