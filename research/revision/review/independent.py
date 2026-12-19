"""Independent integer and rational checks. No imports from the construction or legacy checkers."""
from collections import Counter
from itertools import combinations
from math import gcd, lcm, prod
from fractions import Fraction as F
from pathlib import Path
import csv, json
root=Path(__file__).resolve().parent
if not __debug__:raise SystemExit("Assertions must be enabled")
def rot(p,k):
 x,y=p if k<6 else p[::-1]
 for _ in range(k%6):x,y=-y,x+y
 return x,y
def image(P,k,shift):
 Q=sorted(rot(p,k) for p in P); a,b=Q[0] if shift else (0,0)
 return tuple((x-a,y-b) for x,y in Q)
def layout(T):
 return min(tuple(sorted(image(P,k,False) for P in T)) for k in range(12))
def shape(P):
 return min(image(P,k,True) for k in range(12))
def bounds(P):
 return tuple((min(z),max(z)) for z in zip(*[(x,y,x+y) for x,y in P]))
def diff(C,P,weight):
 # Refine collinear segments implicitly by their signed endpoint differences.
 for (x,y),(u,v) in zip(P,P[1:]+P[:1]):
  assert (x,y)!=(u,v)
  if x==u:axis,line,i,j=0,x,y,v
  elif y==v:axis,line,i,j=1,y,x,u
  else:assert x+y==u+v; axis,line,i,j=2,x+y,x,u
  C[axis,line,i]+=weight; C[axis,line,j]-=weight
def read_input(d):
 T=d['cells']; s=d['side']; n=d['den']; mode=d['mode']
 if d['name']=='Prime73':
  original=json.loads((root/'hex73.json').read_text())
  assert (n,s,T)==(original['N'],original['L'],original['tiles'])
  assert gcd(s,*(v for p in T for t in p for v in t))==1
 C=Counter();sig=Counter()
 for P in T:
  assert all(type(i) is int for t in P for i in t) and len(set(map(tuple,P)))==len(P)
  (a,b),(c,e),(u,v)=bounds(P)
  if mode in ('perfect','hexagon'): assert max(map(abs,[a,b,c,e,u,v]))<=s
  l=u-a-c; r=b+e-v
  assert 0<=min(l,r)<=max(l,r)<=min(b-a,e-c)
  # Build the convex intersection from its six supports, allowing zero slots.
  V=[(a+l,c),(b,c),(b,e-r),(b-r,e),(a,e),(a,c+l)]
  V=[p for i,p in enumerate(V) if p!=V[i-1]]
  W=list(map(tuple,P)); assert len(V)==len(W) and any(W==V[i:]+V[:i] for i in range(len(V)))
  assert (2*(b-a)*(e-c)-l*l-r*r)*n==6*s*s
  diff(C,P,1); sig[shape(P)]+=1
 if mode=='local':
  for P,Q in combinations(T,2):
   assert any(b<=c or d<=a for (a,b),(c,d) in zip(bounds(P),bounds(Q)))
 else:
  if mode=='arm':
   w=54*s//139; assert w*139==54*s
   H=[(0,0),(w,0),(w,s),(0,s)]
  else:H=[(0,-s),(s,-s),(s,0),(0,s),(-s,s),(-s,0)]
  diff(C,H,-1);assert all(v==0 for v in C.values())
  if mode!='arm':assert len(T)==n
 assert sorted(sig.values())==([1]*(n-4)+[2,2] if mode=='hexagon' else [1]*len(T))
 return layout(T),tuple(sorted(sig))
def corpus():
 groups=Counter();orbits=set();N=0
 for f in sorted((root/'input').glob('*.json')):
  d=json.loads(f.read_text()); L,S=read_input(d);N+=len(d['cells'])
  if d['name'].startswith('Side'):groups[S]+=1;orbits.add(L)
  print(d['name'],d['mode'],'pieces',len(d['cells']),'classes',len(S))
 assert len(orbits)==12 and sorted(groups.values())==[4,4,4]
 print('D6 checks:',N,'tiles; side 504:',len(orbits),'orbits, 3 tile sets of multiplicity 4')
D=4435200
R=[tuple(map(int,r)) for r in list(csv.reader((root/'solution24.csv').open()))[1:]]
def square():
 assert [i for i,*_ in R]==list(range(1,25))
 assert len(set(v for _,x,y,w,h in R for v in (w,h)))==48
 assert all(w*h*24==D**2 and 0<=x<x+w<=D and 0<=y<y+h<=D for _,x,y,w,h in R)
 # Compressed Cartesian grid, tested cell by cell.
 xx,yy=([*sorted(set(r[j]+s*r[j+2] for r in R for s in (0,1)))] for j in [1,2])
 assert len(xx)==14 and len(yy)==13
 for a in xx[:-1]:
  for b in yy[:-1]:
   assert sum(x<=a<x+w and y<=b<y+h for _,x,y,w,h in R)==1
 for j,S in [(1,xx),(2,yy)]:
  for a in S:
   spans=[(r[3-j],r[3-j]+r[5-j]) for r in R if a in (r[j],r[j]+r[j+2])]
   lo=min(x for x,y in spans);hi=max(y for x,y in spans)
   assert sum(y-x for x,y in spans)==(1 if a in (0,D) else 2)*(hi-lo)
 print('Template: 156 elementary grid cells, connected supports, 48 distinct lengths')
 return xx,yy
def det(A):
 a=[list(row) for row in A]; n=len(a); d=1
 for k in range(n-1):
  u=a[k][k];assert u>0
  for i in range(k+1,n):
   for j in range(k+1,n):
    a[i][j],r=divmod(a[i][j]*u-a[i][k]*a[k][j],d);assert r==0
  d=u
 return a[-1][-1]
def factors(n):
 n=abs(n);assert n>0;k=2
 while k*k<=n:
  if n%k==0:
   yield k
   while n%k==0:n//=k
  k+=1
 if n!=1:yield n
def frame(xx,yy):
 def graph(x,j):
  E=[(0,len(x)-1)]+[(x.index(r[j]),x.index(r[j]+r[j+2])) for r in R]
  assert len(set(E))==25
  for a,b in combinations(range(len(x)),2):
   v=set(range(len(x)))-{a,b};seen={min(v)}
   for _ in range(len(v)):
    for i,k in E:
     if i in v and k in v and (i in seen or k in seen):seen.update((i,k))
   assert seen==v
  return E
 E=graph(xx,1);J=graph(yy,2);J[0]=J[0][::-1]
 def row(e,n):return [int(i==e[1])-int(i==e[0]) for i in range(n)]
 X=[row(e,14) for e in E];Y=[row(e,13) for e in J]
 def dot(v,w):return sum(a*b for a,b in zip(v,w))
 assert all(dot(x,y)==0 for x in zip(*X) for y in zip(*Y))
 G=[[dot(x,y) for y in zip(*X)] for x in zip(*X)]
 def forest(*omit):
  I=[i for i in range(14) if i not in omit]
  return det([[G[i][j] for j in I] for i in I])
 d=forest(0)
 # Two-root forest minors give d times effective resistance. Polarize.
 C=[[0 if i==j else forest(i,j) for i in range(14)] for j in range(14)]
 T=[[(C[i][l]+C[j][k]-C[i][k]-C[j][l])//2 for k,l in E] for i,j in E]
 assert all(dot(t,x)==d*X[i][j] for i,t in enumerate(T) for j,x in enumerate(zip(*X)))
 assert all(dot(t,y)==0 for t in T for y in zip(*Y))
 assert d==296350 and T[0][0]==161215 and gcd(d,T[0][0])==5
 T.append([0]*25); a=[r[0] for r in T];I=range(1,26);assert len(set(a[1:]))==25
 # Instead of trusting an lcm, enumerate primes which can collide in the first column.
 primes=sorted({q for i,j in combinations(I,2) for q in factors(a[i]-a[j]) if q>24})
 collisions=0
 for q in primes:
  freq=Counter(x%q for x in a[1:]); singles=[h for h in range(1,25) if freq[a[h]%q]==1]
  for i,j in combinations(I,2):
   if (a[i]-a[j])%q==0:
    collisions+=1;assert any((T[i][h]-T[j][h])%q for h in singles)
 K=[prod(a[i]-a[j] for j in I if j!=i) for i in range(1,25)]
 gs=[gcd(a[i]-a[j],*(k*(T[i][h]-T[j][h]) for h,k in enumerate(K,1))) for i,j in combinations(I,2)]
 assert lcm(*gs)==34927200000
 print('Frame: 169 deletions, d =',d,'T00 =',T[0][0],';',len(primes),'candidate primes > 24;',collisions,'pairs distinguished in round 2; lcm =',lcm(*gs))
 return T
def valuation(q):return (q.numerator & -q.numerator).bit_length()-(q.denominator & -q.denominator).bit_length()
def family():
 a=[F(w,D) for i,x,y,w,h in R]; b=[F(h,D) for i,x,y,w,h in R]
 assert max(a+b)==F(7,8) and max(x/y for x in a for y in a if x<y)==F(384,385)
 assert min(map(valuation,a+b))==-8 and max(map(valuation,a+b))==5
 assert all(max(factors(n),default=1)<=11 for x in a+b for n in (x.numerator,x.denominator))
 for i,A0,ref in [(24,a,F(123759,16777216)),(25,b,F(3,437))]:
  gap=min((abs(v*prod(F(k+1,k) for k in range(j,i,2))-1),j,r) for j in range(2+i%2,i+1,2) for r,v in enumerate(A0,1))
  assert gap[0]==ref>F(1,260);print('tail',i,gap)
 total=0
 for m in range(24,260):
  r=1+m%2;N=3*m+r;A=F(3,N);c=F(r,N); S=1+c;W=1-c;t=(A+c*c/2)/S;B=S-t
  assert c<t<1
  def peel(x,y,count,stop,clip):
   for j in range(count,stop,-1):
    assert x*y==j*A+clip**2/2 if clip else x*y==j*A
    h=A/x;assert min(x,y-h)>clip
    yield x+h
    x,y=y-h,x
   if clip:
    assert c<min(x,y) and max(x,y)<S and x*y-clip**2/2==A
   else:
    copies=stop//24
    for slot in range(copies):
     for u,v in zip(a,b):
      if N==77 or slot==1:u,v=v,u
      assert x*u*y*v/copies==A
      yield x*u+y*v/copies
  lengths=list(peel(F(1),W,m,48 if N==385 else 24,0))+list(peel(W,F(1),m,24,0))
  lengths+=list(peel(*((S,B) if r==1 else (B,S)),m+r-1,1,c))
  assert len(lengths)==len(set(lengths))==N-2
  total+=len(lengths)
 assert total==100064;print('236 inputs, 100064 half-perimeters, both exceptions included')
if __name__=='__main__':
 corpus();frame(*square());family();print('PASS')
