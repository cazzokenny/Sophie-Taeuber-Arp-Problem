"""Study 24. Exact symbolic identities and a finite check independent of the Lean code."""
from collections import defaultdict
from itertools import product, combinations
from math import gcd
import sympy as S
if not __debug__:
    raise RuntimeError("Assertions required")

s,t,u,v,x,y,w,z=S.symbols('s t u v x y w z',real=True)
def mat(s,t,u,v):
    return S.Matrix([[s,u+S.I*v],[u-S.I*v,t]])
P,Q=mat(s,t,u,v),mat(x,y,w,z)
W=P-Q
assert all(S.expand(a)==0 for a in W*P.adjugate()*W+W.det()*Q-(P.det()-Q.det())*W)
assert S.expand(-W.det()*s*x-(s*w-x*u)**2-(s*z-x*v)**2-(s-x)*(s*Q.det()-x*P.det()))==0
r=s+t-2*u
assert S.expand((s+t+r)**2-12*P.det()-2*((s-t)**2+(t-r)**2+(r-s)**2)-12*v**2)==0
for B,T in [(S.Matrix([[0,1],[1,0]]),mat(t,s,u,v)),(S.Matrix([[1,1],[0,-1]]),mat(s,r,s-u,v))]:
    assert all(S.expand(a)==0 for a in B.H*P.conjugate()*B-T)
    assert B.det()==-1
print("Hermitian transformation, adjugate, positivity and perimeter identities passed.")
def shape(s,t,a,d):
    # Intersect the six support lines in cyclic order, dropping zero edges.
    V={(a,0),(s,0),(s,t-d),(s-d,t),(0,t),(0,a)}
    def tr(V):
        X=min(x for x,y in V)
        Y=min(y for x,y in V)
        return tuple(sorted((x-X,y-Y) for x,y in V))
    copies=[]
    for _ in range(6):
        copies.extend((tr(V),tr({(y,x) for x,y in V})))
        V={(-y,x+y) for x,y in V}
    return min(copies)

# A point of CP^1 is identified by the reduced real and imaginary
# coordinates of the quotient or by the point at infinity.
lines=defaultdict(set)
for i,j,k,l in product(range(-2,3),repeat=4):
    A,B=i*i+j*j,k*k+l*l
    if not A+B:continue
    C,D=i*k+j*l,j*k-i*l
    m=gcd(B,C,D)
    lines[(C//m,D//m,B//m) if m else None].add((A,B,C,D))
flat=[list(a) for a in lines.values()]
def vals(s,t,u,v):
    return sorted(min(s*i+t*j+u*k+v*l for i,j,k,l in a) for a in flat)[:3]
byarea=defaultdict(list)
rows=0
for s,t in product(range(1,10),repeat=2):
    for a,d in product(range(min(s,t)+1),repeat=2):
        A=2*s*t-a*a-d*d
        if A<=0:continue
        r=s+t-a-d
        assert vals(s,t,a+d,a-d)==sorted([s,t,r])
        byarea[A].append(((2*s,2*t,a+d,a-d),shape(s,t,a,d),(s,t,r)))
        rows+=1
checked=sharp=0
for group in byarea.values():
    for (p,h,b),(q,k,c) in combinations(group,2):
        assert (h==k)==(sorted(b)==sorted(c))
        v=[i-j for i,j in zip(p,q)]
        assert all(i%2==0 for i in v)
        S1,S2,U,V=[i//2 for i in v]
        g=gcd(S1,S2,U,V)
        gap=U*U+V*V-S1*S2
        assert g>0 and gap>0
        if h!=k:
            assert gap>=2*g*g
            sharp+=int(gap==2)
        checked+=1
assert sharp
print("Compared",rows,"positive-area boxes, both widths at most nine, with",len(lines),"Gaussian lines per box.")
print("Checked",checked,"equal-area pairs against translated dihedral vertex sets.")
print("Noncongruent pairs attaining gap two:",sharp)
