"""Exact polygon and arithmetic tests for Study 20.01. No Lean output used."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
from math import isqrt

def arms(p,l):
    m,t=divmod(p,3)
    A=F(3,p)
    s=l*A
    for i in range(m):
        a=F(-1)+i*A if i<l else s+F(t,p)+(i-l)*A
        b=a+A
        y=1 if i<l else -1
        for k in range(2):
            yield [(x+v,-v) if k else (x,v) for x,v in [(a,0),(b,0),(b,y),(a,y)]]

def middle(p,l,j):
    m,t=divmod(p,3)
    A,c=F(3,p),F(t,p)
    S=1+c
    # Local coordinates are X=x+1-s and Z=z+1-s.
    for d,k in enumerate((j,m+t-j)):
        w=(k*A+c*c/2)/S
        h=A/w
        assert c<w<S-c and S-(k-1)*h>c
        def convert(points):
            shift=l*A-1
            if d:
                return [(shift+S-x,x-z) for x,z in points]
            return [(shift+x,z-x) for x,z in points]
        for i in range(k-1):
            yield convert([(0,i*h),(w,i*h),(w,(i+1)*h),(0,(i+1)*h)])
        yield convert([(0,(k-1)*h),(w,(k-1)*h),(w,S),(c,S),(0,S-c)])

def supports(P):
    return [(min(t),max(t)) for t in zip(*((x,y,x+y) for x,y in P))]

def disjoint(A,B):
    R=[(max(a,c),min(b,d)) for (a,b),(c,d) in zip(A,B)]
    (a,b),(c,d),(e,f)=R
    return any(x>=y for x,y in R) or max(a+c,e)>=min(b+d,f)

def audit(p,l,j):
    polys=list(arms(p,l))+list(middle(p,l,j))
    assert len(polys)==p
    spans=[supports(P) for P in polys]
    assert all(disjoint(a,b) for a,b in combinations(spans,2))
    A,c=F(3,p),F(p%3,p)
    outer=[defaultdict(int) for _ in range(3)]
    intervals=[[] for _ in range(3)]
    exceptions=[]
    for P,S in zip(polys,spans):
        assert all(-1<=a<b<=1 for a,b in S)
        edges=list(zip(P,P[1:]+P[:1]))
        area=abs(sum(x*v-y*u for (x,y),(u,v) in edges))/2
        assert area==A
        L=[[F(0),F(0)] for _ in range(3)]
        for (x,y),(u,v) in edges:
            a,b=x-u,y-v
            i=(a,b,a+b).index(0)
            length=max(abs(a),abs(b))
            assert length>0
            t=(x,y,x+y)[i]
            side=S[i].index(t)
            L[i][side]+=length
            outer[i][t]+=length*(2*side-1)
        diff=[b-a for a,b in L]
        assert diff[0]==diff[1]==-diff[2]
        if len(P)!=4:
            exceptions.append(diff[0])
            for (a,b),(u,v) in zip(S,L):
                assert b*v-a*u>A-F(1,2)
        else:
            assert diff==[0]*3
            for i,((a,b),(u,v)) in enumerate(zip(S,L)):
                if u:
                    assert (b-a)*u==A
                    intervals[i].append((a,b))
    assert sorted(exceptions)==[-c,c] and c.denominator%p==0
    for f,T in zip(outer,intervals):
        assert {a:b for a,b in f.items() if b}=={-1:-1,1:1}
        assert len(T)+2<p
    # In this family the two point supports are opposed on y.
    assert ordp(c,p)==-1
    for a,b in intervals[1]:
        assert ordp(b-a,p)==0 and ordp(A/(b-a),p)==-1
    return sum(map(len,intervals)),len(intervals[1])

def ordp(x,p):
    if not x: return 999
    a,b=x.as_integer_ratio()
    d=0
    while a%p==0:
        a//=p
        d+=1
    while b%p==0:
        b//=p
        d-=1
    return d

# Compare the two residue-class identities with direct finite sums.
def moments(p):
    levels=[F(i,p**k) for k in (0,1,2) for i in (-p-1,-1,1,p+1)]
    T=list(combinations(sorted(set(levels)),2))
    flux=defaultdict(int)
    for a,b in T:
        flux[a]-=1/(b-a)
        flux[b]+=1/(b-a)
    for r,d in product(levels,range(-2,4)):
        C={t for t in flux if ordp(t-r,p)>=d}
        K=sum(a in C and b in C for a,b in T)
        assert ordp(sum(flux[t] for t in C),p)>=1-d
        assert ordp(sum((t-r)*flux[t] for t in C)-K,p)>=1
    return 6*len(levels)

primes=[p for p in range(7,61) if all(p%k for k in range(2,isqrt(p)+1))]
cases=[(p,l,j) for p in primes for l in sorted({0,p//6,p//3})
       for j in sorted({1,2,p//6+1,p//3})]
counts=[audit(*t) for t in cases]
print("Study 20.01:",len(cases),"rational tilings,",sum(p for p,l,j in cases),"polygons,",sum(t[0] for t in counts),"directional intervals.")
print("Area, disjointness, endpoint flux, strict count and reduced denominator tested for primes",primes)
print("Study 20.02: exact imbalance order and",sum(t[1] for t in counts),"unit horizontal step heights checked.")
print("Residue-class tests:",sum(moments(p) for p in primes))
