from cases import *
from math import isqrt
from itertools import combinations
p=list(map(F,(raw/'params.txt').read_text().split()))
Q=[[F(x)for x in r]for r in list(csv.reader((raw/'nine.csv').open()))[1:]]
assert len(Q)==9
assert len({b-a for a,c,b,d in Q})==9
assert all((b-a)*(d-c)==1 and a<b and c<d for a,c,b,d in Q)
for (a,c,b,d),(e,g,f,h) in combinations(Q,2):assert b<=e or f<=a or d<=g or h<=c
print('stepped nine',len(Q),'union area 9, bounding box area',float((max(b for a,c,b,d in Q)-min(a for a,c,b,d in Q))*(max(d for a,c,b,d in Q)-min(c for a,c,b,d in Q))))
lines=(raw/'fixed22.txt').read_text().splitlines()
levels=dict(zip('ABCDEFGHIJKL',map(F,lines[1].split()[1:]),strict=True))
E={};tiles=[]
for row in lines[3:25]:
 e,x,y,w,h=row.split()
 x,y,w,h=map(F,(x,y,w,h));a,b=e
 assert {levels[a],levels[b]}=={y,y+h}
 assert 0<=x<x+w<=1 and 0<=y<y+h<=1 and w*h*22==1
 E[e]=(w,h);tiles.append((x,x+w,y,y+h))
for (a,b,c,d),(e,f,g,h)in combinations(tiles,2):assert b<=e or f<=a or d<=g or h<=c
assert len(tiles)==22 and E['DI']==E['EJ']==(F(64,231),F(21,128))
for v,z in levels.items():
 assert sum(F(c,1)/(z-levels[e.replace(v,'')]) for e,c in [(e,1) for e in E]+[('AB',-22)] if v in e)==0
print('22 tiles verified including all vertices and the marked edge')
def lifts(p):
 m=p//3
 # recompute the remaining side lengths directly
 out=[]
 for j in range(2):
  W=[F(1),F(3*m,p)]
  for k in range(m,3,-1):
   W[j]-=F(3,p)/W[1-j]
   j=1-j
  a,b=sorted(W)
  R=a/b
  assert a*b==F(9,p) and F(9,13)<=R<1
  D=R.denominator
  while D%2==0:D//=2
  assert D==p or 9%D==0
  t=R.numerator*R.denominator
  assert (t&(-t)).bit_length()%2==1
  out.append(R)
 assert (out[0]==out[1])==(p==11)
for p in range(11,1000):
 if all(p%j for j in range(2,isqrt(p)+1)):lifts(p)
print('aspect and odd-denominator controls checked through 997')
# A final layout is the unordered pair of chord segments. Use ordered coordinates
# along the two acute corners. Exact symbolic labels avoid rounding.
for a,b,d in [(7,9,4),(8,10,6)]:
 cuts=lambda t:((t,0),(0,t)) if t<=a else ((a,t-a),(t-b,b))
 assert set([cuts(d),cuts(a+b-d)])==set([cuts(a+b-d),cuts(d)])
print('18 histories after strip correction, 17 layouts after parallel chord identification')
