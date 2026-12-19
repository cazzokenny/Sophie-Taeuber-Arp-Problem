"""Independent exact audit of the two strip computations in the 2214 edition.

Read certificate data as text. Check every recorded interval and directly
solve the small-denominator linear congruences using modular inverses.
Only the standard library is needed. Run with assertions enabled.
"""
from pathlib import Path
from ast import literal_eval
from collections import Counter, defaultdict
from itertools import product
from functools import lru_cache
from math import gcd, isqrt, prod
import re
if not __debug__:
    raise SystemExit("Assertions must be enabled")
P=119989756886297
K=[254744,289779,716677,833152,1198076,1575863,1657303,1692338]
home=Path(__file__).resolve().parents[1]/'src'/'Plus'
def source(s):
    return (home/('More67'+s+'.lean')).read_text()
def family(tag):
    return sorted(home.glob('More67'+tag+'*.lean'))
def require_prime(n):
    assert 2<=n<len(primes) and primes[n]
primes=bytearray([1])*(1700001)
primes[:2]=bytes(2)
for q in range(2,isqrt(len(primes)-1)+1):
    if primes[q]:
        primes[q*q::q]=bytes((len(primes)-1-q*q)//q+1)
@lru_cache(None)
def width(k,h,t):
    a=k*prod(range(h-1,h-1-2*t,-2))
    b=prod(range(h,h-2*t,-2))
    d=gcd(a,b)
    return a//d,b//d

@lru_cache(None)
def sq(r,m):
    return {r*i*i%m for i in range(m)}
def local(m,i,j,c,d,e,f):
    for x in sq(c,m):
        for y in sq(d,m):
            if gcd(x,y,m)>1:
                continue
            s,t=x+y,i*y-j*x
            if m==32 and s*t%32:
                continue
            if s%m in sq(e,m) and t%m in sq(f,m):
                return True
    return False
small=(1,2,3,6)
large=small+tuple(P*x for x in small)
counter=Counter()
for c,d,e,f in product(large,large,small,small):
    x=6*P*c*d*e*f
    by_filter=all(x%m in sq(1,m) for m in [5,7,11])
    assert by_filter==(isqrt(x)**2==x)
    if not by_filter:
        continue
    assert c*d in [P*i*j for i,j in product(small,repeat=2)]
    for i,j in product([1,2],repeat=2):
        counter['square']+=1
        if local(32,i,j,c,d,e,f):
            counter['after32']+=1
            assert not local(3,i,j,c,d,e,f)
print("Square-class tests",counter['square'],"survive mod 32",counter['after32'],"survive both 0")

short=defaultdict(dict)
for p in family('EP'):
    data=p.read_text()
    y,k,h,start,stop=re.search(r': Clear (true|false) (\d+) (\d+) (\d+) (\d+)',data).groups()
    k,h,start,stop=map(int,(k,h,start,stop))
    rows=literal_eval(data.split('(l:=')[1].split(') (by')[0])
    assert len(rows)==stop-start
    key=(k,h,y=='true')
    for t,l in enumerate(rows,start):
        assert t not in short[key]
        short[key][t]=l

def prefix(k,h,y,limit):
    keys=[(1,1),(1,2)] if y else [(1,1),(1,2),(2,1),(2,2)]
    rows=short.pop((k,h,y))
    assert sorted(rows)==list(range(limit))
    for t,ls in rows.items():
        a,b=width(k,h,t)
        D,C=24*a*a,P*b*b
        assert len(ls)==len(keys)
        for (q,inv),(i,j) in zip(ls,keys):
            assert q>1 and -D*inv%q==1
            for x in range(q):
                val=(D*x*x*(1-x)-C*(j-(1+j)*x)) if y else (D*x*(1-x)-C*(i-(i+j)*x))
                assert val%q
            counter['points']+=1
            counter['residues']+=q
for k in K:
    row=source('Row'+str(k))
    raw=re.findall(r': Safe (\d+) (\d+) :=\s+safe \(r:=(\d+)\) \(q:=(\d+)\)',row)
    assert [int(r[1]) for r in raw]==list(range(k-3,k))
    for kk,h,r,q in raw:
        h,r,q=map(int,(h,r,q))
        assert int(kk)==k
        prefix(k,h,True,192)
        prefix(k,h,False,r)
        if h%2:
            assert r==1
        else:
            require_prime(q)
            assert h<2*q and q==h+1-2*r and q%2==1
            for a,b in product(small,repeat=2):
                for sign in (-1,1,2,4):
                    assert pow(P*a*b*sign,q//2,q)==q-1
        counter['positions']+=1+h//2
assert not short
print("All indexed width positions including the enlarged end",counter['positions'])
print("Short root exclusions",counter['points'],"affine residues",counter['residues'])

min_margin=None
for k,c in product(K,[1,2,3]):
    M=(k-3)//2
    intro=source('YQ%d_%d'%(k,c))
    parts=re.findall(r'import Plus.More67(YP\d+_\d+_\d+)',intro)
    bands=literal_eval(intro.split('List Band :=')[1].split('theorem')[0].strip())
    marks={}
    for key in parts:
        for a,b,low,e,size,l in re.findall(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\[[0-9, ]+\])⟩',source(key)):
            a,b,low,e,size=map(int,(a,b,low,e,size))
            qs=literal_eval(l)
            assert size==len(qs) and low==min(qs)
            for q in qs:
                require_prime(q)
                assert q not in marks and 2**e<=q and q>2*b and M%q+1<a
                assert pow(24*P*c,q//2,q)==q-1
                marks[q]=(a,b,e)
    lo=192
    for hi,bits in bands:
        assert lo<=hi and (4*(M+1))**32<=lo**32*2**bits
        weight=sum(e for l,r,e in marks.values() if l<=lo and hi<=r)
        for t in (lo,hi):
            margin=509*t+384*weight-26240-4*bits*t
            assert margin>0
            min_margin=margin if min_margin is None else min(margin,min_margin)
        counter['bands']+=1
        lo=hi+1
    assert 509*lo>26240+128*(M+1)
    counter['primes']+=len(marks)
print("Long bands",counter['bands'],"prime occurrences",counter['primes'],"least endpoint slack",min_margin)

def factors(h,t,b):
    f=Counter({2:3,3:1})
    for x in range(h,h-2*t,-2):
        q=2
        while q*q<=x:
            if x%q==0:
                while x%q==0:
                    x//=q
                while b%q==0:
                    f[q]+=1
                    b//=q
            q+=1
        if x!=1:
            while b%x==0:
                b//=x
                f[x]+=1
    assert b==1
    return sorted(f.items(),reverse=True)
def divisors(fs,bound):
    current=[1]
    for q,e in fs:
        current=[d*q**i for d in current for i in range(e+1) if (d*q**i)**3<=bound]
    yield from current
def denoms(k,h,t):
    a,b=width(k,h,t)
    fs=factors(h,t,b)
    cap=576*k*b//(P-24*k*k)
    counter['raw']+=prod(e+1 for q,e in fs)
    allowed=set(divisors(fs,cap))
    for v in allowed:
        # Solve the congruence directly, independently of the multiplier.
        A,C,M=576*a,24*(24*b//v),P*v
        g=gcd(C,M)
        if A%g==0:
            assert M//g>k*v
            n=A//g*pow(C//g,-1,M//g)%(M//g)
            assert n==0 or n>=k*v
            counter['solvable']+=1
    counter['visits']+=len(allowed)
    return allowed

pending={(k,h,t):denoms(k,h,t) for k in K for h in range(k-3,k) for t in range(2,8)}
def vector(s):
    return [int(n) for n in re.findall(r'\d+',s)]
for file in family('VD'):
    data=file.read_text()
    for block in data.split('def starts')[1:]:
        tag,start=block.split(' : List Nat :=',1)
        k,h,t,j=map(int,tag.split('_'))
        ds=vector(start.split('theorem')[0])
        a,b=width(k,h,t)
        fs=literal_eval(block.split('ClearList %d %d %d '%(k,a,b))[1].split(' starts')[0])
        cap=576*k*b//(P-24*k*k)
        weights=vector(block.split('(ws:=')[1].split(') (by')[0])
        vs=[d*r for d in ds for r in divisors(fs,cap//d**3)]
        assert len(weights)==len(vs)
        for v,w in zip(vs,weights):
            pending[k,h,t].remove(v)
            m=P*v
            r=576*a*w%m
            s=24*(24*b//v)*w%m
            assert (s==0 and r!=0) or (0<s and s*k*v<=m and (r==0 or r>=s*k*v))
        counter['batch']+=1
assert all(not left for left in pending.values())
print("General Y widths",len(pending),"batches",counter['batch'],"unpruned divisor count",counter['raw'])
print("Divisors checked",counter['visits'],"solvable congruences",counter['solvable'],"in-range numerators 0")
print("All strip checks passed.")
