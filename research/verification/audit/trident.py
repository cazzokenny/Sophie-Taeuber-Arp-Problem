"""Independent finite regression of the geometry in Study 05.13.
The universal exclusion is proved in Lean. No sampled exclusion is used."""
from collections import Counter
from itertools import product
from math import gcd

assert __debug__

def clip(poly,A,B,C):
    def test(pt):
        return A*pt[0]+B*pt[1]-C
    out=[]
    for u,v in zip(poly,poly[1:]+poly[:1]):
        r,t=test(u),test(v)
        if r<=0:out.append(u)
        if r*t<0:
            pair=[x*t-y*r for x,y in zip(u,v)]
            assert all(k%(t-r)==0 for k in pair)
            out.append(tuple(k//(t-r) for k in pair))
    return out

def area(s,*ineq):
    poly=[(s,0),(0,s),(-s,s),(-s,0),(0,-s),(s,-s)]
    for cut in ineq:
        poly=clip(poly,*cut)
    return sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))

def tip(s,a,b):
    return 2*(s+a)*(s+a+b)-max(a,0)**2-max(a+b,0)**2

def mid(s,a,b,c):
    return 2*(s-a)*(s+b)-max(-a,0)**2-(s-c)**2+max(-b-c,0)**2

def prime(p):
    return p>=2 and all(p%i for i in range(2,1+int(p**.5)))

cases=Counter()
signs=Counter()
for s in range(2,10):
    H=6*s*s
    X=range(1-s,s)
    for a,b,c,d in product(X,repeat=4):
        if a>=c or b>=d or max(abs(a+b),abs(b+c),abs(c+d))>=s:continue
        L=area(s,(1,0,a),(1,1,a+b))
        M=area(s,(-1,0,-a),(0,1,b),(1,1,b+c))
        N=area(s,(-1,0,-c),(-1,-1,-b-c),(0,1,d))
        R=area(s,(0,-1,-d),(-1,-1,-c-d))
        assert (L,M,N,R)==(tip(s,a,b),mid(s,a,b,c),mid(s,-d,-c,-b),tip(s,-d,-c))
        assert min(L,M,N,R)>0 and L+M+N+R<H
        den=H//gcd(H,L,M,N,R)
        assert den<11 or not prime(den)
        signs[(b+c>0)-(b+c<0)]+=1
        if b+c<0:
            a,b,c,d=-d,-c,-b,-a
            L,M,N,R=R,N,M,L
        cases[(a>=0,a+b>=0)]+=1
        C,D=s-c,s-d
        assert N+R==C*C+2*(s-b)*C+D*D-s*s
        assert R==(2*D*(C+D-s) if d>=0 else D*(D+2*C)-s*s)
        if a>=0 and a+b<0 and 3*(c-a)==2*s and 2*(a+2*b)==-3*s and 3*d==-2*s:
            assert L+3*N==s*s
assert len(cases)==4 and len(signs)==3
print('Exact half-plane clipping for',sum(cases.values()),'paths at sides 2 through 9.')
print('All four areas agree, including both orientations and the middle equality.')
print('Oriented sign cases:', sorted(cases.items()),'Middle signs:',sorted(signs.items()))
