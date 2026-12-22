#!/usr/bin/env python3
"""Positive and negative controls for the local verifier. Only uses temporary copies."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
import sys
from unittest.mock import patch
sys.dont_write_bytecode = True
import replay
import certificates
import fractional

class Checks(unittest.TestCase):
    def test_hash_rejection(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            f = root/'demo'
            f.write_bytes(b'correct')
            (root/'SHA256SUMS').write_text(replay.digest(f)+'  demo\n')
            with patch.object(replay,'ROOT',root),patch.object(replay,'LOCK',{}),contextlib.redirect_stdout(io.StringIO()):
                replay.check_files()
                f.write_bytes(b'changed')
                with self.assertRaises(RuntimeError):
                    replay.check_files()
                f.write_bytes(b'correct')
                (root/'extra').write_bytes(b'added')
                with self.assertRaises(RuntimeError):
                    replay.check_files()

    def test_graph(self):
        with contextlib.redirect_stdout(io.StringIO()):
            g,_,c = replay.read_graph()
        for which, size, queries in [('base',167,478),('core',168,479),('full',237,771)]:
            active = replay.select(which,g)
            self.assertEqual(len(active),size)
            self.assertEqual(sum(c[n] for n in active),queries)
        self.assertIn('FundamentalSU2',replay.select('core',g))
        self.assertNotIn('SU2Endpoint',replay.select('core',g))
        self.assertEqual(len(replay.select('su2',g)),169)
        self.assertIn('SU2Endpoint',replay.select('su2',g))
        self.assertEqual(replay.closure(g,['WindowSU2','GibbsSU2','MixingSU2','MixingOpposite']),set(g))
        with self.assertRaises(RuntimeError):
            replay.closure(g,['MissingSource'])

    def test_recorded_evidence(self):
        load=lambda f: json.loads((replay.ROOT/'evidence'/f).read_text())['modules']
        a=load('full.json')
        b=load('quick.json')
        self.assertEqual(len(a),237)
        self.assertEqual(len(b),72)
        self.assertEqual(sum(len(x['queries']) for x in a.values()),771)
        for n,r in a.items():
            self.assertEqual(replay.digest(replay.LEAN/(n+'.lean')),r['source'])
            for _,ax in r['queries']:
                self.assertLessEqual(set(ax),replay.ALLOWED)
        for n,r in b.items():
            self.assertEqual(r['object'],a[n]['object'])
            self.assertEqual(sorted(r['queries']),sorted(a[n]['queries']))
        lines=(replay.ROOT/'evidence'/'kernel.log').read_text().splitlines()
        self.assertEqual(sum(x.startswith('P1_AXIOMS ') for x in lines),112)
        self.assertIn('P1_KERNEL_PASS roots=112 project=2227 external=4099',lines)

    def test_source_packs(self):
        self.assertEqual(len(replay.LOCK),10)
        for n,r in replay.LOCK.items():
            self.assertEqual(replay.digest(replay.ROOT/'sources'/(n+'.pack')),r['sha256'])
        rows=(replay.META/'origin.tsv').read_text().splitlines()[1:]
        self.assertEqual(len(rows),237)
        self.assertEqual(sum(r.endswith('\tR2') for r in rows),167)
        for item in rows:
            n,h,_=item.split('\t')
            self.assertEqual(h,replay.digest(replay.LEAN/(n+'.lean')))

    def test_diagnostics(self):
        good = "'t' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
        self.assertEqual(replay.inspect_output('A',good,1),[('t',sorted(replay.ALLOWED))])
        self.assertEqual(replay.inspect_output('A',"'f' does not depend on any axioms",1),[('f',[])])
        for bad in [good.replace('propext','AssumedStep'),good+'\nsorryAx',good+'\nerror: bad',
                    good+'\nerror(lean.invalidField): wrong',good+'\n'+good,'']:
            with self.assertRaises(RuntimeError):
                replay.inspect_output('A',bad,1)

    def test_integer_witnesses(self):
        with contextlib.redirect_stdout(io.StringIO()):
            certificates.check()
            fractional.check()
        with self.assertRaises(ValueError):
            fractional.proof(18,12,24000,360)
        with self.assertRaises(ValueError):
            certificates.reproduce(44,7)

if __name__ == '__main__':
    unittest.main()
