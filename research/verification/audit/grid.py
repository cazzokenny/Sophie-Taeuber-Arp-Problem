"""Independent check of the rational coordinate grid and exclusion conventions."""
from fractions import Fraction
from math import gcd, lcm, isqrt
from bisect import bisect_left, bisect_right
from itertools import product
from pathlib import Path

Q=504
raw={Fraction(p,q) for q in range(3,Q+1,3) for p in range(1-q,q)}
grid=sorted(Fraction(p,q) for q in range(1,Q+1) if lcm(q,3)<=Q
            for p in range(1-q,q) if gcd(p,q)==1)
assert raw==set(grid) and len(grid)==len(raw)==51659
assert all(grid[j]<grid[j+1] for j in range(len(grid)-1))
tot=list(range(Q+1))
for p in range(2,Q+1):
    if tot[p]==p:
        for k in range(p,Q+1,p):
            tot[k]-=tot[k]//p
assert len(grid)==1+2*sum(tot[q] for q in range(2,Q+1) if lcm(q,3)<=Q)
print('02 coordinate grid OK, raw',sum(2*q-1 for q in range(3,Q+1,3)),
      'distinct',len(grid),'verified by direct reduction and totient sum')

def endpoint(c,w,sign):
    # Check both boundary inclusions by comparing with direct fraction bisection.
    a,b=0,len(grid)
    if sign*w<=0:return a if sign==1 else b
    while a<b:
        i=(a+b)//2
        t=grid[i]
        z=c*t.denominator+w*t.numerator
        if (z<0 if sign==1 else z>=0):
            a=i+1
        else:
            b=i
    return a

cases=0
for w in [1,2,3,11,168,335,501,503,504,509,10**20+7]:
    for c in set(range(-530,531))|{w,w-1,0,1-w,-w}:
        assert endpoint(c,w,1)==bisect_left(grid,Fraction(-c,w))
        assert endpoint(c,-w,-1)==bisect_right(grid,Fraction(c,w))
        assert endpoint(c,-w,1)==0 and endpoint(c,w,-1)==len(grid)
        cases+=4
print('02 boundary and sign cases OK',cases)
for k in range(3,10):
    for area in range(1,500):
        T=isqrt(6*area*10**12//k)
        assert k*T*T<=6*area*10**12<k*(T+1)**2
        for w in (1,5):
            T=isqrt(2*w*area*10**12//3)
            assert 3*T*T<=2*w*area*10**12<3*(T+1)**2
print('01 and 02 squared tangent lower bounds OK')
# The six runs at nine pieces. Counts are transcribed from Study 02,
# so these equalities check internal consistency only.
rows=[(298,103274,103274,0,0,0),(213,763521,763412,109,0,0),
      (190,2301142,2262762,38378,1,1),(186,3296832,3206010,90773,13,36),
      (263,2011473,1974964,36492,12,5),(255,295592,293030,2560,2,0)]
assert all(v==sum(t) for _,v,*t in rows)
counts=list(map(sum,zip(*rows)))
assert counts==[1405,8771834,8603452,168312,28,42]
print('02 column totals only',counts)
