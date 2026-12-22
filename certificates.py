#!/usr/bin/env python3
"""Independent exact-integer reproduction of the rational bounds in ExchangeCertificates.lean."""
from pathlib import Path
import re
import sys

D = 10_000_000
CASES = (369, 115, 67, 53, 48, 46, 45, 44)

def q(x):
    return x*x + (D-x)**2

def inverse_floor(num, den):
    a, b = D//2, D+1
    while b-a > 1:
        x = (a+b)//2
        if q(x)*den <= num*D**2:
            a = x
        else:
            b = x
    if not (a > D//2 and q(a)*den <= num*D**2):
        raise ValueError('Insufficient purity')
    return a

def reproduce(m, steps):
    u = inverse_floor(m-1, m)
    seq = [u]
    for _ in range(steps):
        for _ in range(3):
            u = inverse_floor(u**4, D**4)
            seq.append(u)
        r = (D*u**2)//q(u)
        if not (r > D//2 and r*q(u) <= D*u**2):
            raise ValueError('Temporal step')
        u = r
        seq.append(r)
    if 4098*u**2 < 4097*D**2:
        raise ValueError('Final step')
    return seq

def check():
    source = (Path(__file__).resolve().parent/'lean/ExchangeCertificates.lean').read_text(encoding='utf-8')
    for j,m in enumerate(CASES, 1):
        header = f'theorem cert{m} : Certificate (1/{m}) {j} := by'
        if m == 44:
            header = 'theorem chain44 : Chain (1/44) 8 (9999873/10000000) := by'
        block = source.split(header,1)[1]
        block = block.split(f'#print axioms cert{m}',1)[0]
        values = [int(x) for x in re.findall(r'\((\d+)/10000000\)',block)]
        seq = reproduce(m, j)
        expected = [seq[0]]
        for k in range(j):
            a,b,c,r = seq[4*k+1:4*k+5]
            expected.extend([r,a,b,c])
        if values != expected:
            raise ValueError('Different witnesses at '+str(m))
        print(f'1/{m}: {j} steps, factor {2**j}, final weight >= {seq[-1]}/{D}')

if __name__ == '__main__':
    check()
