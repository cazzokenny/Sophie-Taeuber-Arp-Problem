"""Independent checks for Studies 01 and 02. No search tables or Lean exports."""
from fractions import Fraction as Q
from math import isqrt
from itertools import product
import sympy as S

def square(x):
    return isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def clips(poly, *cuts):
    """Successive left half-planes on a CCW polygon. Result is twice coordinate area."""
    for f in cuts:
        new = []
        for u, v in zip(poly, poly[1:]+poly[:1]):
            i,j=f(*u),f(*v)
            if i>=0:
                new.append(u)
            if i*j<0:
                new.append(tuple(a+(b-a)*Q(i,i-j) for a,b in zip(u,v)))
        poly=new
    return sum(x*w-y*z for (x,y),(z,w) in zip(poly,poly[1:]+poly[:1]))

def main():
    H=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    U=[(0,0),(2,0),(1,1),(0,1)]
    assert clips(H)==6 and clips(U)==3
    # Any rational cap height is detected without enumerating rational numbers.
    pairs=[(k,i) for k in range(2,24) for i in range(1,k//2+1)
           if square(1+Q(6*i,k))]
    assert pairs==[(2*i,i) for i in range(1,12)]
    print('All 2 <= K < 24 cap equations give exactly the central cuts',pairs)
    assert not any(square(1+Q(3*i,m)) or (3*i<m and square(Q(3*i,m)))
                   for m in range(2,5) for i in range(1,m))
    # Reconstruct all equations from their admissible count ranges.
    p,q,a,b,c=S.symbols('p q a b c')
    def roots(xs,*vs):
        G=S.groebner(xs,*vs,domain=S.QQ,order='lex')
        z=vs[-1]
        e=G.polys[-1].as_expr()
        assert e.free_symbols <= {z} and e!=0
        F=S.Poly(e,z,domain=S.QQ)
        return F.degree(),set(F.ground_roots())
    n=0
    for k in range(3,10):
        R=set()
        for i in range(1,k):
            for j in range(i+1,k):
                if j>k-i-j:
                    continue
                n+=1
                d,T=roots([2*(1-q)*(1-p-q)*k-6*i,(2*(1-p)*(1+q)-q**2)*k-6*j],p,q)
                assert not any(0<t<1 for t in T)
                R.update(T)
        print('Whole Y with i < j, K',k,'rational q',sorted(R))
    print('Full Y count triples checked (including K=9)',n)
    for m in range(2,5):
        r=0
        for i,j in product(range(1,m),repeat=2):
            if i+j>m: continue
            for other in [2*(1-b)*(2-a-b),a*(a+2*b)]:
                d,T=roots([m*(2*b*(2-a)-b**2)-3*i,m*other-3*j],a,b)
                if i+j<m:
                    assert not any(0<t<1 for t in T)
                    r+=1
        print('Half Y branches with positive third count, m',m,r)
    for top in [2*(1-b)*(2-c-b),3-4*b+b**2-c**2]:
        d,T=roots([4*a*(2*c+a)-3,4*(2*b*(2-c)-b**2-a**2)-3,4*top-3],b,c,a)
        print('Double Y elimination in a, degree',d,'rational roots',sorted(T))
        assert not T
    # Signed-polygon clipping from vertices, no six-support area formula.
    n=0
    split=[0,0,0]
    for s in range(2,14):
        for i,j,r in product(range(1,s),range(1,s),range(1,2*s)):
            a,b,c=Q(i,s),Q(j,s),Q(r,s)
            if not (a<b and c+b<2): continue
            A=clips(U,lambda x,y:a-y,lambda x,y:c+a-x-y)
            B=clips(U,lambda x,y:y-b,lambda x,y:x+y-c-b)
            C=clips(U,lambda x,y:x-c,lambda x,y:b-y,lambda x,y:x+y-c-a)
            D=clips(U,lambda x,y:c-x,lambda x,y:y-a,lambda x,y:c+b-x-y)
            assert A==a*(2*c+a) and C==2*b*(2-c)-b*b-a*a and A+B+C+D==3
            assert B==(2*(1-b)*(2-c-b) if c+b>=1 else 3-4*b+b*b-c*c)
            split[(c+b>1)-(c+b<1)+1]+=1
            n+=1
    assert all(split)
    print('Clipped double Ys',n,'below / at / above transition',split)
    print('PASS. Symbolic rational-root checks and finite polygon tests are distinct.')
if __name__=='__main__':
    main()
