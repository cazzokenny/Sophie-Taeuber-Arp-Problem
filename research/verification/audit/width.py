"""Study 32. Standalone symbolic calculation in support coordinates."""
import sympy as S

from collections import defaultdict
t=S.Matrix(S.symbols('t:6'))
M=S.Matrix(6,6,lambda i,j:int((i-j)%6 in (1,5))-int(i==j))
# Central and six neighbouring supports in a single chart.
rows=[S.Matrix(S.symbols('n%d_0:6'%j)) for j in range(6)]
def dot(a,b):return (a.T*M*b)[0]
def width(a,i):return a[i%6]+a[(i+3)%6]
conditions=[]
for j,n in enumerate(rows):
    b=rows[(j+1)%6]
    conditions.extend([n[(j+3)%6]+t[j],
        n[(j+2)%6]-t[(j+1)%6]+t[j],
        n[(j-2)%6]-t[(j-1)%6]+t[j],
        (M*n)[(j+2)%6]-(M*b)[(j-1)%6]])
variables=[v for row in rows for v in row]+list(t)
A,_=S.linear_eq_to_matrix(conditions,variables)
basis=S.Matrix.hstack(*A.nullspace())
z=S.Matrix(S.symbols('z:'+str(basis.cols)))
sol=dict(zip(variables,basis*z))
for i in range(6):
    lhs=dot(t,rows[i]+rows[(i+3)%6]-2*t)
    rhs=sum((M*t)[j]*(width(rows[j],i)-width(t,i)) for j in range(6))
    assert S.expand((lhs-rhs).xreplace(sol))==0
print('32.01 OK, constraint rank',A.rank(),'nullity',basis.cols,'all six flux identities')
def q(a):
    x,y,z,v=a
    return x*y+x*z+y*z-v*v
def Z(t,i):
    a=M*t
    v=(a[i]-a[(i+3)%6])/2
    return S.Matrix([a[i]-v,a[(i+1)%6]+v,a[(i-1)%6]+v,v])
b=rows[0]
turn=S.Matrix([b[(j+3)%6] for j in range(6)])
for i in range(6):
    x,y=Z(t,i),Z(b,(i+3)%6)
    assert S.expand(2*q(x)-dot(t,t))==0
    # Polarization before imposing equal area.
    assert S.expand(-2*q(x-y)-2*dot(t,turn)+dot(t,t)+dot(b,b))==0
    assert S.expand(dot(t,turn)-dot(t,b)+4*x[3]*y[3])==0
print('32.03 OK, six rotated charts, reflection and factor of two')
# Check the arithmetic in the two branches by generating integral coordinate
# tuples independently of any polygons in the Lean source. The range is small
# enough for a direct scan. Only the congruence tests are exercised here.
unit=large=equal=0
for p in (11,13,17,19,23,29,31,37,41,61,149,307):
    bank=defaultdict(list)
    for m in (1,2):
        area=3*p*m*m
        for v in range(-int(S.sqrt(area//2)),int(S.sqrt(area//2))+1):
            # Set y <= z to reduce the loop, then restore all permutations.
            for y in range(abs(v),int(S.sqrt(area+v*v))+1):
                for x in range(abs(v), (area+v*v)//max(1,y)+2 if y else area+1):
                    if x+y==0:continue
                    z,r=divmod(area+v*v-x*y,x+y)
                    if r or z<y:continue
                    for Y,Z_ in {(y,z),(z,y)}:
                        if x+v>0:bank[S.Rational(x+v,m)].append((m,(x,Y,Z_,v)))
    for length,group in bank.items():
        buckets=defaultdict(list)
        for m,U in group:
            inv=pow(next(x for x in U if x%p),-1,p)
            k=tuple(x*inv%p for x in U)
            for n,V in buckets[k]:
                d=-q([n*a-m*b for a,b in zip(U,V)])
                assert d>=0 and d%(p*m*n)==0
                if length.p%p:
                    assert d%(p*p*m*n)==0
                    unit+=1
                else:
                    g=int(S.gcd(m,n))
                    assert g*length>=p and d<=144*g*g*(m*n)**2
                    large+=1
                if d==0:
                    assert all(n*a==m*b for a,b in zip(U,V))
                    equal+=1
            buckets[k].append((m,U))
assert unit and large
print('32.03 arithmetic cross-check, unit',unit,'non-unit',large,'zero distance',equal)

# Check the high-aspect-ratio denominator inequality without case splits.
A,U,V,W=S.symbols('A U V W')
I,J,K=2*A+U,2*A+V,2*A+W
assert S.expand(A*(I*J+J*K+K*I)-I*J*K-(4*A**3-A*(U*V+V*W+U*W)-U*V*W))==0
# Independent finite incidence check. One unit of angle is 60 degrees.
from itertools import product
def good(word):
    return sum(x==y==2 for x,y in zip(word,word[1:]+word[:1]))
caps=[]
for n in (3,4,5):
    words=[w for w in product((1,2),repeat=n) if sum(w)==3*(n-2)]
    assert all(w.count(1)==6-n for w in words)
    caps.append(max(map(good,words)))
assert caps==[0,1,3]
mx=0
for size in (1,2,3):
    for angles in product((1,2),repeat=size):
        if sum(angles)!=3:continue
        a,b=angles.count(1),angles.count(2)
        for through,left,right in product((0,1),repeat=3):
            for turning in range(b+1):
                count=through+left+right+turning
                cost=4*count+3*(5*through+4*(left+right+turning))
                assert count<=4*a and cost<=67*a
                mx=max(mx,cost)
assert mx==67
for value in (2,3,6):
    for n in range(1,value+1):
        for w in product((1,2),repeat=n):
            if sum(w)!=value or w==(2,2,2):continue
            assert w.count(2)<=w.count(1)+(value==2)
assert [4+3*k+67*(3-i) for i,k in enumerate(caps)]==[205,141,80]
print('32.02 local incidence arithmetic OK, nonhexagonal caps',caps,'largest flat charge in half-units',mx)
