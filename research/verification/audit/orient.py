"""Study 13. Recover the sign obstruction by factoring the global quadrics.
The only inputs are the outer triangle and the central vertices."""
import sympy as s
from itertools import combinations,product
assert __debug__
def V(a,b): return s.Matrix([a,b])
def line(p,q):
    d=q-p
    return s.Matrix([[d[1],-d[0]]])
def intersection(L,b,M,c): return L.col_join(M).inv()*V(b,c)
def signed(ps):
    return s.expand(sum(s.det(p.row_join(q)) for p,q in zip(ps,ps[1:]+ps[:1])))
H=s.Symbol('H')
t=list(s.symbols('r:3'))
vars=t+[H]
tri=[V(1,0),V(0,1),V(0,0)]
z=[V(1,5),V(3,4),V(2,9)]
L=[line(tri[i-1],tri[i]) for i in range(3)]
R=[line(z[i],z[(i+1)%3]) for i in range(3)]
assert all(s.det(a.col_join(b)) for a,b in combinations(L+R,2))
seed={t[i]:(R[i]*z[i])[0] for i in range(3)}
seed[H]=15
e=[intersection(L[i],H*(L[i]*tri[i])[0],R[i],t[i]) for i in range(3)]
c=[intersection(R[i-1],t[i-1],R[i],t[i]) for i in range(3)]
assert [x.subs(seed) for x in c]==z
polys=[[e[i],H*tri[i],e[(i+1)%3],c[(i+1)%3]] for i in range(3)]+[c]
areas=[signed(p) for p in polys]
assert [q.subs(seed) for q in areas]==[128,32,56,9]
assert s.expand(sum(areas)-H**2)==0
choices=[]
for q in areas[:3]:
    _,fac=s.factor_list(q)
    assert len(fac)==2
    terms=[]
    for f,exp in fac:
        assert exp==1 and s.Poly(f,*vars).total_degree()==1
        assert f.subs({v:0 for v in vars})==0
        terms.append(f/f.subs(seed))
    assert s.expand(q-q.subs(seed)*terms[0]*terms[1])==0
    choices.append(terms)
blocked=set()
for forms in product(*choices):
    M=s.Matrix(forms).jacobian(vars)
    for k in M.T.nullspace():
        if not all(k): continue
        assert s.expand(k.dot(s.Matrix(forms)))==0
        for parity,centre in product([-1,1],repeat=2):
            blocked.add(tuple(parity*s.sign(x) for x in k)+(centre,))
print('13. Recovered forbidden signs from global intercept quadrics',sorted(blocked))
assert {(-1,1,1,t) for t in (-1,1)}|{(1,-1,-1,t) for t in (-1,1)} <= blocked
