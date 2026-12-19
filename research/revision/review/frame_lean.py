from independent import *
from pathlib import Path
dst=root.parent/'formal'/'Poly'
X,Y=square()
T=frame(X,Y)[:25]
def ends(j,V):return [(0,len(V)-1)]+[(V.index(r[j]),V.index(r[j]+r[j+2])) for r in R]
E=ends(1,X);J=ends(2,Y);J[0]=J[0][::-1]
def potentials(row):
 u=[None]*14;u[0]=0
 for _ in range(14):
  for i,(a,b) in enumerate(E):
   if u[a]!=None:u[b]=u[a]+row[i]
   if u[b]!=None:u[a]=u[b]-row[i]
 assert [u[b]-u[a] for a,b in E]==row
 return u
# The square of widths 275d_i fits D exactly. Coordinates are given as integers.
with (dst/'FrameData.lean').open('w') as o:
 print('''import Std
/-! Data from platers and contributors, solution24.csv, under the included MIT license.
The potentials are computed independently by two-root forest determinants. -/
namespace Poly.Frame
def hEdge : List (Nat × Nat) := ''',E,file=o)
 print('def vEdge : List (Nat × Nat) :=',J,file=o)
 print('def coords : List (Nat × Nat × Nat × Nat) :=',[(x,y,w,h) for i,x,y,w,h in R],file=o)
 print('def potentials : List (List Int) := [\n'+',\n'.join('  '+str(potentials(t)) for t in T)+']\nend Poly.Frame',file=o)
