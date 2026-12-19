"""Study 23. Independent determinant, clipping and polynomial checks."""
from fractions import Fraction as Q
from math import comb
from sympy import symbols, resultant, factor, Poly, primerange, Rational, sqrt, expand

x,y,R,d,w,a,b,A=symbols('x y R d w a b A')
def area(poly):
    return sum(a*e-b*c for (a,b),(c,e) in zip(poly,poly[1:]+poly[:1]))/2
def cut(p,f,h):
    out=[]
    for u,v in zip(p,p[1:]+p[:1]):
        i,j=f(*u)-h,f(*v)-h
        if i<=0:out.append(u)
        if i*j<0:out.append(tuple(a+i*(b-a)/(i-j) for a,b in zip(u,v)))
    return out
def straight(a,b):
    whole=[(Q(0),Q(0)),(a,Q(0)),(a,b),(Q(0),b)]
    dirs=(lambda x,y:x,lambda x,y:y,lambda x,y:x+y)
    tab={}
    for axis,L in enumerate((a,b)):
        for sign in (-1,1):
            f=lambda x,y:sign*dirs[axis](x,y)
            t=min(f(*u) for u in whole)+L/3
            one=cut(whole,f,t)
            rem=cut(whole,lambda x,y:-f(x,y),-t)
            for g in dirs:
                vals=[g(*u) for u in rem]
                j=(max(vals)+min(vals))/2
                two=cut(rem,g,j)
                three=cut(rem,lambda x,y:-g(x,y),-j)
                assert all(area(P)==a*b/3 for P in [one,two,three])
                assert set((rem[0][0]+rem[2][0]-u,rem[0][1]+rem[2][1]-v) for u,v in two)==set(three)
                k=frozenset(frozenset(P) for P in [one,two,three])
                tab[k]=tab.get(k,0)+1
    assert sorted(tab.values())==[1]*8+[2]*2

rect=area([(x,0),(R,0),(R,y),(x,y)])
trap=area([(0,0),(x,0),(x,y),(0,x+y)])
pent=area([(0,x+y),(x,y),(R,y),(R,1),(0,1)])
assert expand(rect+trap+pent-R)==0
g=factor(resultant(3*rect-R,3*trap-R,y))
print("Junction resultant in physical x",g)
assert expand(2*g-3*(3*x**2*(R-x)-2*R*(R-2*x)))==0
q=area([(0,d),(w,d-w),(w,b),(0,b)])
assert expand(q-(w*(b-d)+w**2/2))==0
print("Clipped quadrilateral area",q)
n=0
for p in primerange(11,1000):
    m=p//3
    S=Q(3*m,p)
    e,o=Q(1),Q(1)
    for k in range(m,3,-1):
        if k%2:e,o=e,o*Q(k-1,k)
        else:e,o=e*Q(k-1,k),o
    assert e==Q(2*comb(2*(m//2),m//2),4**(m//2))
    frames=[sorted((e,S*o)),sorted((o,S*e))]
    assert (frames[0]==frames[1])==(p==11)
    for short,long in frames:
        assert short*long==Q(9,p)
        r=short/long
        assert Q(9,13)<=r<1
        assert Q(6,p)<short**2
        assert not sqrt(Rational(6,p)).is_rational
        straight(short,long)
        f=Poly(g.subs(R,Rational(r)),x,domain='QQ')
        assert f.is_irreducible
        assert f.count_roots(0,Rational(r)/2)==1
        assert f.count_roots(-10,10)==3
        n+=1
print(n,"frames. In each, 12 side histories, 10 layouts and 12 half-turn matches.")
print("All physical cubics irreducible over Q with exactly one root in (0,R/2).")
print("This finite audit is separate from the all-prime kernel proof.")
