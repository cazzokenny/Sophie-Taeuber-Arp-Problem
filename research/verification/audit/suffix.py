"""Study 29. Recheck the stored suffix tests by finite-field gcd and integer roots."""
from ast import literal_eval
from collections import Counter
from math import gcd,isqrt
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Assertions required")
src=(Path(__file__).resolve().parents[1]/'src'/'Poly'/'Suffix.lean').read_text()
def read(family,typ):
    rows=[]
    for k,b in re.findall(r'def '+family+r'(\d+) : List '+typ+r' := \[(.*?)\]',src,re.S):
        assert int(k)==len(rows)
        block=[literal_eval('('+a+')') for a in re.findall('⟨(.*?)⟩',b)]
        assert len(block)<=100
        rows.extend(block)
    return rows

# Little-endian polynomials. The affine projective obstruction amounts
# to coprimality with X^q-X together with a unit leading coefficient.
def trim(p,q):
    p=[c%q for c in p]
    while p and not p[-1]:p.pop()
    return p
def mod(p,f,q):
    p=trim(p,q)
    while len(p)>=len(f):
        k=len(p)-len(f)
        m=(p[-1]*pow(f[-1],-1,q))%q
        for j,c in enumerate(f):p[j+k]-=c*m
        p=trim(p,q)
    return p
def mul(p,r,q):
    s=[0]*(len(p)+len(r))
    for i,c in enumerate(p):
        for j,d in enumerate(r):s[i+j]+=c*d
    return trim(s,q)
def coprime(f,q):
    a,b=[1],[0,1]
    n=q
    while n:
        if n&1:a=mod(mul(a,b,q),f,q)
        b=mod(mul(b,b,q),f,q)
        n//=2
    a+=[0,0]
    a[1]-=1
    a=trim(a,q)
    while a:f,a=a,mod(f,a,q)
    return len(f)==1

cases=read('case','Test')
squares=read('sq','Sq')
assert len(cases)==3322 and len(squares)==832
kinds=Counter()
for t,i,j,a,b,q in cases:
    assert q>=5 and all(q%r for r in range(2,isqrt(q)+1)) and gcd(a*b,q)==1
    if t==0:
        f=[-j*b,(i+j)*b,a,-a]
    else:
        # Expand (ib - (tb+a)X - a X^2)^2 with correction terms.
        f=mul([i*b,-(t*b+a),-a],[i*b,-(t*b+a),-a],q)
        assert len(f)==5
        f[2]-=4*a*j*b
        f[4]-=4*a*a
    assert f[-1]%q and coprime(trim(f,q),q)
    kinds[len(f)-1]+=1
for n,i,a,b,root in squares:
    assert n>i>=0 and n*b>a>0 and b>0
    value=(a+n*b)**2-4*i*a*b
    floor=isqrt(value)
    assert floor==root and floor**2!=value
print("Stored suffix exclusions checked by polynomial gcd, grouped by degree",dict(sorted(kinds.items())))
print("Strict nonsquare intervals recomputed by integer square root",len(squares))
print("The branch generation and the geometric reduction are outside this check.")
