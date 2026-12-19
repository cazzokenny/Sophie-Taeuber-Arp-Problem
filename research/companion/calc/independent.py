"""Independent controls for Papers 18, 26, 32, 33, 34 and 36. Standard library only."""
from fractions import Fraction as Q
from math import factorial, floor, gcd
from itertools import product
k,p=289779,119989756886297
t=Q(13562557279648168363,259264742527420331184)
u=Q(448290176805612304,515845824067901439)
L,R,h=t,1-u,u-t
delta=Q(24*k*k,p)
AL=L*(k+delta-delta*L)-1
AR=R*(k-delta+delta*R)-1
def r(z):return h/(h+2*z)
def phi(z):return (1+3*r(z)**2)/4
def primitive(z):return z*(1+3*r(z))/4
assert (floor(AL),floor(AR))==(15157,37948)
beta=2*phi(max(L,R))-1
cap=AL*(1+2*primitive(L)/L)+AR*(1+2*primitive(R)/R)
assert beta>Q(35997,100000) and cap<Q(142915463,1000)
assert all((h+x)*(1-(3*r(x)-1)/2)==x+2*primitive(x) for x in [L,R,h])
best=max(o+min(2*o,floor((cap-(1+2*beta)*o)/(1-beta))) for o in range(53106))
assert best==142914 and k-3-best==146862
print('Gate exact floor bounds',floor(AL),floor(AR),'relaxed optimum',best,'remaining',k-3-best)
assert next(m for m in range(3,141) if factorial(m-1)//2%2**134==0)==139
print('Frame threshold by direct factorial divisibility = 139')
# Local factors of the mass estimate. Count with an independent quadratic-residue histogram.
from collections import Counter
def chi(p):return (0,1,0,-1)[p%4]
def local(A,p,j):
 if not j:return 1
 if p==2:
  e=(A&-A).bit_length()-1
  return 2**j*(1 if j<=e+1 else 1-chi(A>>e))
 if A%p:return (p-chi(p))*p**(j-1)
 P=(p-1)*(1+chi(p))
 if j==1:return P+1
 return P*p**(j-1)+(p**2*local(A//p**2,p,j-2) if A%p**2==0 else 0)
n=0
for q in [2,3,5,7,11,13,17,19]:
 for j in range(1,11):
  m=q**j
  if m>6000:break
  a=Counter(x*x%m for x in range(m))
  for A in list(range(1,65))+[m,m*q,3*m,5*m,7*m]:
   assert sum(v*a[(-A-t)%m] for t,v in a.items())==local(A,q,j)
   n+=1
print(n,'prime-power circle counts matched')
for s in [1,-1]:
 A=Q(1,6)*(1+Q(s,4))
 B=Q(2,3)*(1+Q(s,16))
 assert B-A==Q(1,2)
print('Half-grid coefficient increment',Q(1,2))
for a,b in [(1,1),(3,0)]:assert 8*b+Q(19,2)+16<=Q(67*a,2)
assert [Q(67,2)*d+w for d,w in zip([3,2,1],[2,Q(7,2),Q(13,2)])]==[Q(205,2),Q(141,2),40]
for d in (4,13):print('Short reading classes',d,sum(j*j for j in range(1,d+1))-1,d*d-1)
solutions=[]
for i,j,a,c,d,e in product(range(2),repeat=6):
 if i+j==1+a-e and i+1-j==1+c-d:
  assert a+c+d+e in (1,3)
  if a+c+d+e==3:solutions.append((i,j,a,c,d,e))
assert len(solutions)==4 and (1,1,1,1,1,0) in solutions
print('Crossing orientations with three receiving regions',len(solutions))
