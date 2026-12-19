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
def box(a,b,l,u,cut=0,low=False):
    if cut and low:return [(a+cut,l),(b,l),(b,u),(a,u),(a,l+cut)]
    if cut:return [(a,l),(b,l),(b,u-cut),(b-cut,u),(a,u)]
    return [(a,l),(b,l),(b,u),(a,u)]

def strips(w,h,n,A,first,cut=0):
    a,b=F(0),F(0)
    for k in range(n,1,-1):
        assert (w-a)*(h-b)==k*A+F(cut*cut,2)
        if first=='H':
            t=b+A/(w-a)
            yield box(a,w,b,t)
            b=t;first='V'
        else:
            r=a+A/(h-b)
            yield box(a,r,b,h)
            a=r;first='H'
        assert w-a>cut and h-b>cut
    yield box(a,w,b,h,cut)

def example(p):
    m,r=divmod(p,3);A=F(3,p);c=F(r,p);S=1+c;W=1-c
    out=[]
    def add(region,f,polys):
        for poly in polys: out.append((region,[f(x,y)for x,y in poly]))
    add('U',lambda x,y:(x+c-y,y),strips(W,F(1),m,A,'H'))
    add('V',lambda x,y:(x+c,-y),strips(W,F(1),m,A,'V'))
    t=(A+c*c/2)/S
    def mid(x,y):return (x-1,S-x-y)
    add('T',mid,[box(0,S,0,t,c,True)])
    add('G',lambda x,y:mid(x,y+t),strips(S,S-t,m+r-1,A,'H' if r==1 else 'V',c))
    return out

raw=root/'raw'
poly=root.parent/'lean'/'Poly'
def boxcode(p):return '⟨'+','.join(str(z) for w in bounds(p) for z in w)+'⟩'
def generate(name,T):
 n=len(T)
 s=lcm(*(v.denominator for p in T for t in p for v in t))
 T=[[(int(x*s),int(y*s))for x,y in p] for p in T]
 C=Counter(); seen={}; remove=[]; cert=[]; spec=set()
 for j,P in enumerate(T):
  a2=sum(x*v-y*u for (x,y),(u,v) in zip(P,P[1:]+P[:1]))
  if a2<0:P.reverse()
  assert abs(a2)*n==6*s*s and max(abs(v) for t in bounds(P) for v in t)<=s
  (a,b),(c,e),(u,v)=bounds(P);l=u-a-c;r=b+e-v
  assert 0<=min(l,r)<=max(l,r)<=min(b-a,e-c)
  V=[(a+l,c),(b,c),(b,e-r),(b-r,e),(a,e),(a,c+l)]
  V=[p for i,p in enumerate(V) if p!=V[i-1]]
  assert any(P==V[i:]+V[:i] for i in range(len(V)))
  diff(C,P,1)
  q=shape(P)
  if q in seen:
   i=seen[q]; k=next(k for k in range(12) if image(T[i],k,True)==image(P,0,True))
   remove.append(j);cert.append(f'witness t{name} {i} {j} {k} = true')
  else:
   seen[q]=j
   key=sum((h-l)**2 for l,h in bounds(P))
   assert key not in spec,(name,j,key)
   spec.add(key)
 H=[(0,-s),(s,-s),(s,0),(0,s),(-s,s),(-s,0)]
 diff(C,H,-1)
 assert not any(C.values())
 assert all(any(b<=c or d<=a for (a,b),(c,d) in zip(bounds(P),bounds(Q))) for P,Q in combinations(T,2))
 print(name,n,len(seen),s,remove)
 typ='t'+name
 for i in reversed(remove):typ='('+typ+'.eraseIdx '+str(i)+')'
 cert.append('('+typ+'.map Box.spectrum).Nodup')
 rows=',\n  '.join(map(boxcode,T))
 (poly/(name+'.lean')).write_text(f'''import Poly.Congruence
namespace Poly
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
def t{name} : List Box := [
  {rows}]
theorem cert{name} : t{name}.length = {n} ∧
    t{name}.all (rowOK {s} {n}) = true ∧
    Balanced (hex {s}) t{name} ∧
    '''+' ∧\n    '.join(cert)+f''' := by
  decide +kernel
#print axioms cert{name}
end Poly
''')
def coords(file):
 d={}
 for row in csv.DictReader(file.open()):d.setdefault(int(row['piece']),[]).append((F(row['x']),F(row['y'])))
 return list(d.values())
def main():
 for p in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,71):
  T=[P for r,P in example(p)]
  path=raw/f'coordinates{p}.csv'
  if path.exists():assert T==coords(path)
  generate('Strip'+str(p),T)
 generate('Lock67', [[(F(x),F(y)) for x,y in P]for P in json.loads((raw/'H67.json').read_text()).values()])
 for f in sorted(raw.glob('hex*.csv')):generate('Gate'+f.stem[3:],coords(f))
 for f in sorted(raw.glob('p139*.csv')):generate('Shift'+f.stem[-1],coords(f))
if __name__=='__main__':main()
