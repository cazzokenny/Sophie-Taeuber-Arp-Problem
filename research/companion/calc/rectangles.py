from cases import *
from math import factorial
from itertools import combinations
from collections import defaultdict
def read(path):
 for r in csv.DictReader(path.open()):
  if 'id' in r:
   x,y,w,h=(F(int(r[k]),4435200) for k in ['x','y','width','height'])
   yield x,x+w,y,y+h
  else:yield tuple(F(t)for t in r.values())
def verify(T,n,D):
 assert len(T)==n
 for a,b,c,d in T:assert 0<=a<b<=D and 0<=c<d<=D and (b-a)*(d-c)*n==D*D
 for (a,b,c,d),(e,f,g,h) in combinations(T,2):
  assert b<=e or f<=a or d<=g or h<=c
 widths=[b-a for a,b,c,d in T]
 return len(set(widths)),all(len(set(r[i:i+2] for r in T))==n for i in (0,2))
def recover(graph,a,b,Y,n):
 # Enumerate faces using predecessor in each rotation. Solve the signed dual differences by BFS.
 rot=[list(map(lambda k:ord(k)-65,s))for s in graph[:-1].split('!')]
 D=factorial(n)
 assert (Y[a],Y[b])==(0,D)
 nxt={}
 for i,links in enumerate(rot):
  for j,v in enumerate(links):nxt[v,i]=(i,links[j-1])
 assert len(nxt)==2*n+2
 side={};count=0
 for k in nxt:
  if k in side:continue
  l=k
  while l not in side:side[l]=count;l=nxt[l]
  assert k==l
  count+=1
 assert len(rot)+count==n+3
 adj=defaultdict(list)
 for (i,j),k in side.items():
  m=-n if {i,j}=={a,b} else 1
  d,r=divmod(D*D*m,(Y[j]-Y[i])*n)
  assert r==0
  adj[k].append((side[j,i],d))
 X={0:0};Q=[0]
 for k in Q:
  for l,d in adj[k]:
   if l not in X:X[l]=X[k]+d;Q.append(l)
   else:assert X[l]==X[k]+d
 assert len(X)==count
 lo=min(X.values())
 T=[]
 for i,j in side:
  if i>=j or {i,j}=={a,b}:continue
  T.append(tuple(sorted([Y[i],Y[j]])+sorted([X[side[i,j]]-lo,X[side[j,i]]-lo])))
 return T
hdr='''import Std
namespace Mondrian
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
'''
def recordAudit():
 rows=[];manifest=[];counts=Counter();out=hdr+'''
structure Pair where
  i : Nat
  j : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def repeated (z : Pair) := decide (z.i < z.j ∧ z.a < z.b ∧ z.c < z.d ∧ z.b-z.a = z.d-z.c)
'''
 for n in range(5,24):
  tally=Counter();alignedFree=Counter()
  for l,row in enumerate((raw/f'exact-{n}-1.txt').read_text().splitlines(),1):
   g,s,t,tail=row.split(maxsplit=3);s,t=int(s),int(t)
   order=[s,t]+[i for i in range(g.count('!')) if i not in (s,t)]
   for k,y in enumerate(tail.strip('; ').split(';')):
    Y=dict(zip(order,map(int,y.split()),strict=True))
    T=recover(g,s,t,Y,n)
    w,u=verify(T,n,factorial(n));tally[w]+=1;counts[n]+=1
    assert w<n
    if u:alignedFree[w]+=1
    i,j=next((i,j) for i,j in combinations(range(n),2) if T[i][1]-T[i][0]==T[j][1]-T[j][0])
    rows.append(f'⟨{i},{j},{T[i][0]},{T[i][1]},{T[j][0]},{T[j][1]}⟩')
    manifest.append((n,l,k,i,j,w,u))
  if tally:print(n,sum(tally.values()),max(tally),sorted(alignedFree.items()))
 assert len(rows)==4376 and counts[23]==1835
 with (root/'record-map.csv').open('w')as f:
  wr=csv.writer(f,lineterminator='\n');wr.writerow(['n','line_1','solution_0','edge_0','second_0','widths','unaligned']);wr.writerows(manifest)
 for i in range(0,len(rows),128):
  part=rows[i:i+128]
  out+=f'def group{i} : List Pair := [\n  '+',\n  '.join(part)+']\n'
  out+=f'theorem duplicates{i} : group{i}.length = {len(part)} ∧ group{i}.all repeated = true := by decide +kernel\n#print axioms duplicates{i}\n'
 (poly/'Drops.lean').write_text(out+'end Mondrian\n')
def examples():
 out=hdr+'''
structure Rect where
  x : Nat
  u : Nat
  y : Nat
  v : Nat
def valid (D n : Nat) (r : Rect) := decide (r.x < r.u ∧ r.u ≤ D ∧ r.y < r.v ∧ r.v ≤ D ∧
    n*(r.u-r.x)*(r.v-r.y)=D*D)
def apart (a b : Rect) := decide (a.u ≤ b.x ∨ b.u ≤ a.x ∨ a.v ≤ b.y ∨ b.v ≤ a.y)
def separated : List Rect → Bool
 | [] => true
 | a::l => l.all (apart a) && separated l
def unaligned (l : List Rect) :=
 (l.map (fun r => (r.x,r.u))).eraseDups.length == l.length &&
 (l.map (fun r => (r.y,r.v))).eraseDups.length == l.length
def widths (l : List Rect) := (l.map (fun r => r.u-r.x)).eraseDups.length
def lengths (l : List Rect) := (l.flatMap (fun r => [r.u-r.x,r.v-r.y])).eraseDups.length
'''
 for name in ['mixed23','unaligned23','solution24']:
  T=list(read(raw/(name+'.csv')));n=len(T)
  D=lcm(*(x.denominator for r in T for x in r))
  T=[tuple(int(x*D)for x in r)for r in T]
  w,u=verify(T,n,D)
  d=len({t for a,b,c,e in T for t in [b-a,e-c]})
  print(name,n,D,w,u,d)
  rows=',\n  '.join('⟨'+','.join(map(str,r))+'⟩' for r in T)
  out+=f'''def {name} : List Rect := [
  {rows}]
theorem table_{name} : {name}.length = {n} ∧ {name}.all (valid {D} {n}) = true ∧
    separated {name} = true ∧ unaligned {name} = {str(u).lower()} ∧
    widths {name} = {w} ∧ lengths {name} = {d} := by decide +kernel
#print axioms table_{name}
'''
 (poly/'Tables.lean').write_text(out+'end Mondrian\n')
if __name__=='__main__':examples();recordAudit()
