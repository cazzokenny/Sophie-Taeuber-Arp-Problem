"""Independent checks in the original curve coordinate and on two quadrics.
Only Python's standard library is required. All arithmetic is exact.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

def valuation(a,q):
    assert a
    v=0
    while a%q==0:
        v,a=v+1,a//q
    return v,a

def cls(a,q):
    v,x=valuation(a,q)
    return v%2, x%8 if q==2 else pow(x,(q-1)//2,q)

def curve(q,A,B):
    # Work on Y^2=X(X+A)(X+B), before changing coordinates.
    shifts=(0,A,B)
    M=max(valuation(d,q)[0] for d in (A,B,B-A))
    delta=3 if q==2 else 1
    def tag(x,y,z):return tuple(cls(a,q) for a in (x,y,z))
    out={tag(1,1,1)}
    for r in shifts:
        f=[s-r for s in shifts]
        y,z=[x for x in f if x]
        f[f.index(0)]=y*z
        out.add(tag(*f))
    for X in range(q**(M+2*delta-1)):
        f=[X+s for s in shifts]
        if any(x%(q**(M+delta))==0 for x in f):continue
        if cls(f[0]*f[1]*f[2],q)==cls(1,q):out.add(tag(*f))
    return out

@lru_cache(None)
def squares(m):
    return {x*x%m for x in range(m)}

@lru_cache(None)
def scaled(d,m):
    return {d*s%m for s in squares(m)}

def quadrics(q,i,j,d,e,f):
    # A primitive tuple is scaled so that t=1 or the first root variable is 1.
    # The latter needs only t divisible by q. Search the actual square sets.
    m=128 if q==2 else q*q
    D,E,H=(scaled(x%m,m) for x in (d,e,f))
    assert any(x%q==0 for x in (d,e,f))
    if any((x+i)%m in E and (x+i+j)%m in H for x in D):return True,False
    return False,any((d+i*r)%m in E and (d+(i+j)*r)%m in H
                     for r in squares(m) if r%q==0)

def candidates(p):
    # Choose the first two magnitudes as arbitrary divisors. The product
    # condition determines the last one by cancelling common prime factors.
    D=6*p
    divisors=[x for x in range(1,D+1) if D%x==0]
    out=set()
    for a,b,s in product(divisors,divisors,[1,-1]):
        c=D//((a*b)//gcd(a,b)**2)
        assert a*b*c==D*gcd(a,b)**2
        out.add((s*a,s*b,c))
    assert len(out)==128
    return out

def compare():
    reps=[(73,97),(29,53),(31,79),(11,59),(13,37),(17,41),(19,43),(23,47)]
    ij=[(1,1),(2,2),(1,2),(2,1)]
    expected=[[32,16,16,16],[8,8,16,4],[4,8,8,8],[4,4,8,8],
              [8,8,4,4],[8,4,4,4],[4,4,8,8],[16,8,8,8]]
    checked=0
    for ps,row in zip(reps,expected):
        assert ps[0]%24==ps[1]%24
        for p in ps:
            assert all(p%k for k in range(2,isqrt(p)+1))
            D=6*p
            values=[]
            for i,j in ij:
                local={q:curve(q,D*i,D*(i+j)) for q in (2,3,p)}
                hits=affine=0
                for triple in sorted(candidates(p)):
                    ok=plain=True
                    for q,z in local.items():
                        a,b=quadrics(q,i,j,*triple)
                        trial=tuple(cls(x*D,q) for x in triple) in z
                        assert trial==(a or b),(q,p,i,j,triple,a,b,trial)
                        ok &= trial
                        plain &= a
                        checked+=1
                    hits+=ok
                    affine+=plain
                if (p,i,j)==(73,1,1):assert (affine,hits)==(15,32)
                values.append(hits)
            assert values==row
            print('Prime',p,'residue',p%24,'orders',*values)
    assert checked==24576
    print('24576 local comparisons agreed. At 73 with gaps 1 and 1 the integral chart gives 15 of 32.')

def good_primes():
    n=0
    for q in (5,7,11,13,17,19,23,29,31,37):
        def char(x):
            a=pow(x,(q-1)//2,q)
            return a if a<=1 else -1
        for i,j in product((1,2),repeat=2):
            def mass(a,b,c):
                return sum((1+a*char(x))*(1+b*char(x+i))*(1+c*char(x+i+j)) for x in range(q))
            for a,b,c in product((-1,1),repeat=3):
                if a==b==c:continue
                u=a*b*c
                assert mass(a,b,c)-mass(u,u,u)==4
                n+=1
    print('Mixed sign weight identity checked in',n,'cases.')

def group_law():
    n=collide=0
    for p,i,j,a,b,c,t in [(11,2,1,101,251,299,20),(13,1,1,623,677,727,30),
                           (17,1,1,2399,2501,2599,70)]:
        A,B=6*i*p,6*(i+j)*p
        def on(P):
            if P is None:return True
            x,y=P
            return y*y==x*(x+A)*(x+B)
        def neg(P):return None if P is None else (P[0],-P[1])
        @lru_cache(None)
        def add(P,Q):
            if P is None:return Q
            if Q is None:return P
            x,y=P
            u,v=Q
            if x==u and y==-v:return None
            m=(3*x*x+2*(A+B)*x+A*B)/(2*y) if x==u else (v-y)/(u-x)
            w=m*m-A-B-x-u
            R=(w,-y-m*(w-x))
            assert on(R)
            return R
        x,y,z=F(a,t),F(b,t),F(c,t)
        P=x*x,x*y*z
        assert on(P)
        U=(x+y)*(x+z)
        H=U,U*(y+z)
        assert on(H) and add(H,H) in (P,neg(P))
        torsion=[None,(F(0),F(0)),(-F(A),F(0)),(-F(B),F(0))]
        assert all(on(T) and add(T,T) is None for T in torsion)
        pts=[add(R,T) for R in (None,P,neg(P),H,neg(H)) for T in torsion]
        assert len(set(pts))==20
        for R,S,T in product(pts,repeat=3):
            assert add(add(R,S),T)==add(R,add(S,T))
            n+=1
            collide+=add(R,S)==T and T is not None and T[1]!=0
    print(n,'rational associativity checks, including',collide,'outer tangents.')

if __name__=='__main__':
    compare()
    good_primes()
    group_law()
