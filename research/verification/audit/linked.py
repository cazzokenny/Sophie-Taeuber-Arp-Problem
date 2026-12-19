"""Study 14. Independent rational half-plane clipping and direct polynomial tests."""
from itertools import product
from collections import Counter
from math import isqrt
import sympy as sym


def clip(poly, a, b, c):
    result = []
    for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]):
        r, s = a*x+b*y-c, a*X+b*Y-c
        if r <= 0:
            result.append((x,y))
        if r*s < 0:
            j, k = r*X-s*x, r*Y-s*y
            assert j%(r-s) == k%(r-s) == 0
            result.append((j//(r-s),k//(r-s)))
    return result


def shoelace(poly):
    return sum(x*Y-y*X for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]))


def split(w,h,s,r,t):
    board = [(0,0),(w,0),(w,h),(0,h)]
    a = clip(clip(board,1,0,s),1,1,s+t)
    b = clip(clip(board,-1,0,r-w),-1,-1,r-w-t)
    c = clip(clip(clip(board,-1,0,-s),0,1,t),1,1,w-r+t)
    e = clip(clip(clip(board,1,0,w-r),0,-1,-t),-1,-1,-s-t)
    areas = tuple(map(shoelace,(a,b,c,e)))
    assert min(areas)>0 and sum(areas)==2*w*h
    return areas,c,e


def ends():
    trials = Counter()
    for w,h in product(range(2,15),repeat=2):
        for s,r,t in product(range(1,w),range(1,w),range(1,h)):
            if s+r>=w:
                continue
            areas,_,_=split(w,h,s,r,t)
            l=s*s if s<=h-t else 2*s*(h-t)-(h-t)**2
            u=r*r if r<=t else 2*r*t-t*t
            assert areas==(2*s*t+l,2*r*(h-t)+u,2*(w-s)*t-u,2*(w-r)*(h-t)-l)
            trials[((s>h-t)-(s<h-t),(r>t)-(r<t))] += 1
    assert len(trials)==9
    print('Doubled area comparison by clipping',sum(trials.values()),'tests, including',
          sum(n for pair,n in trials.items() if 0 in pair),'corner cases')


def census():
    count=odd=base_tests=0
    for p in range(11,200):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        for m in range(2,p//3+1):
            w,h=8*m*p,24*m*m
            t=h//2
            for c in range(1,m//2+1):
                for a in range(1,(m-2*c)//2+1):
                    b=m-2*c-a
                    s,r=8*p*a+3*m*m,8*p*b+3*m*m
                    if min(s,r)<t or s+r>=w:
                        continue
                    assert min(s,r)>t
                    areas,lower,upper=split(w,h,s,r,t)
                    assert tuple(6*j*w*w for j in (a,b,c,c))==tuple(A*p for A in areas)
                    assert {(w+s-r-x,h-y) for x,y in lower}==set(upper)
                    count+=1
                    odd+=m%2
            # Check intermediate bases in every smaller weight, even those
            # not realized by the finite list of compatible layouts.
            for n in range(2,m//2+1):
                for i in range(1,n):
                    d=(3*m*m+8*p*n)**2-96*p*i*m*m
                    assert d<0 or isqrt(d)**2!=d
                    base_tests+=1
    assert count==14495
    print('p between 11 and 199, a <= b, four weights and half-turn',count,
          'layouts including',odd,'with odd m')
    print('Intermediate-base square tests',base_tests)


def identities():
    w,h,s,r,t,p=sym.symbols('w h s r t p')
    # Eliminate the right offset using the two relevant areas. No input
    # polynomials or branch data are read from the Lean project.
    B=2*r*h-t**2
    C=2*(w-s-r)*t+t**2
    M=2*w*h
    assert sym.expand((M-B)*t-C*h - t**2*(t-h)-2*s*t*h)==0
    A=2*s*h-(h-t)**2
    assert sym.expand(C*h-(M-A-B)*t-t*(h-t)*(2*t-h))==0
    assert sym.expand((s+t)**2-2*s*(s+t)-(t**2-s**2))==0
    # A different-variable Y check. A height u=3m/(2p) and long
    # base R=u/2+2n/m give the doubled sloping-branch equations.
    m,n,U,V=sym.symbols('m n U V')
    R=3*m/(4*p)+2*n/m
    x,y=U/(2*p*m),V/(2*p*m)
    assert sym.cancel(4*p*m*m*(p*x*(2*(R-y)+x))-U*(8*p*n+3*m*m-2*V+U))==0
    assert sym.cancel(4*p*m*m*(p*(y**2-x**2))-V**2+U**2)==0
    for d in (-2,-1,1):
        assert (-3*d)%8 not in {i*i%8 for i in range(8)}
    print('Mixed and centered eliminations, pole identity, two scaled Y products and mod 8 OK')


if __name__=='__main__':
    ends()
    census()
    identities()
