#!/usr/bin/env python3
"""Regenerate the rational inequalities of FractionCertificates with integer ratios."""
from fractions import Fraction as F
from pathlib import Path
import math

D = 10**9
# denominator s, number of steps, final upper bound denominator, eventual K
CASES = ((18,13,24000,360), (20,10,60000,900), (44,5,14600,220),
         (500,2,27000,400), (4097,3,52000000,780000))

def upper(test):
    l,r = 0,D
    if not test(F(1)):
        raise ValueError("outside unit interval")
    while r-l > 1:
        k = (l+r)//2
        if test(F(k,D)):
            r=k
        else:
            l=k
    return F(r,D)

def fractions_for(d,n):
    u = upper(lambda x: 1+x*x <= (1-F(1,16*d))**16*(1+x)**2)
    if not 0 < u < 1:
        raise ValueError("initial trace")
    yield [u]
    for _ in range(n):
        v = upper(lambda x: u**4 < x**3)
        row = [v]
        for j in range(3):
            if not 0 < v <= F(1,6):
                raise ValueError("spatial input")
            a = upper(lambda x: (1+v)**4*(1+x**3)**2 <= (1+x*x)**3)
            row.append(a)
            v = a*a
        u=v
        yield row

def term(x):
    return '(%d/%d)' % (x*D, D)

def proof(d,n,m,k):
    rows = list(fractions_for(d,n))
    if not rows[-1][-1]**2 <= F(1,m) <= F(1,8194) or k<=1 or not F(66,m)<F(1,k):
        raise ValueError('final trace or rate')
    out = [f'theorem cert{d} : Certified (1/{d}) {n} (1/{m}) := by',
           f'  have h0 : Chain (1/{d}) 0 {term(rows[0][0])} := .init (by norm_num [Start])']
    for i, row in enumerate(rows[1:], 1):
        a,b,c,e = map(term,row)
        out.extend([f'  have h{i} : Chain (1/{d}) {i} ({e}^2) :=',
                    f'    .step {a} {b} {c} {e} h{i-1} (by norm_num [Advance,Accept])'])
    out.extend([f'  exact ⟨_,h{n},by norm_num⟩', '', f'#print axioms cert{d}'])
    return '\n'.join(out)

def check():
    source=(Path(__file__).resolve().parent/'lean/FractionCertificates.lean').read_text(encoding="utf-8")
    for d,n,m,k in CASES:
        if source.count(proof(d,n,m,k)) != 1:
            raise ValueError('different proof for '+str(d))
        print(f'1/{d}: {n} steps, factor {F(4,3)**n}, final excess <= 1/{m}, K={k}')

if __name__ == '__main__':
    check()
