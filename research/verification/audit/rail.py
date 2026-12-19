"""Independent rational checks for Study 20.02.

Reuses the older polygon generator as test input. All calculations here
use polygon vertices and ordered lists, without importing Lean results.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import contextlib, io, runpy
with contextlib.redirect_stdout(io.StringIO()):
    prev=runpy.run_path(str(Path(__file__).with_name('two_exceptions.py')))

def check_grid(p,l,j):
    m,r=divmod(p,3)
    k,t=F(r,p),F(3*l,p)
    pts=list(prev['arms'](p,l))+list(prev['middle'](p,l,j))
    fees=[F(0)]*5
    caps=[]
    for P in pts:
        x,y,z=zip(*[(x,y,x+y) for x,y in P])
        a,b,c,d,e,f=min(x),max(x),min(y),max(y),min(z),max(z)
        X,Y,Z=list(zip(x,y,z)),[],[]
        for v,w in zip(X,X[1:]+X[:1]):
            if v[1]==w[1]:
                Y.append((v[1],min(v[0],w[0]),max(v[0],w[0])))
            else:
                Z.append('X' if v[0]==w[0] else 'Z' if v[2]==w[2] else '?')
        assert '?' not in Z
        S=abs(sum(x[i-1]*y[i]-x[i]*y[i-1] for i in range(len(P))))/2
        assert S==F(3,p)
        inside=t-1<=a<b<=t+k and t-1<=e<f<=t+k
        assert inside==(len(Y)<2)
        if inside:
            fees[0]+=S
            assert set(Z)=={'X','Z'}
            if Y:
                assert len(Y)==1
                side,left,right=Y[0]
                assert right-left==k and side in [-1,1]
                caps.append((side,left,right))
            else:
                assert S==(b-a)*(f-e)
                assert ((e-a)**2+(f-b)**2-(f-a)**2-(e-b)**2)==-2*S
        else:
            assert len(Y)==2 and all(v[0].denominator%p for v in Y)
            flags=[b<=t-1 and c>=0, f<=t-1 and d<=0, e>=t+k and c>=0, a>=t+k and d<=0]
            assert sum(flags)==1
            arm=flags.index(True)
            assert set(Z)=={('X','Z','Z','X')[arm]}
            fees[1+arm]+=S
    assert sorted(caps)==[(-1,t,t+k),(1,t-1,t-1+k)]
    assert fees==[1+2*k,t,t,1-k-t,1-k-t]
    return sum(not x for x in fees)

def rank_run(p,k,a,b):
    # Insert k new slots at b, then delete the k slots starting at a.
    top=list(range(p))
    midway=top[:b]+[None]*k+top[b:]
    base=midway[:a]+midway[a+k:]
    unchanged=all(label in (None,i) for i,label in enumerate(base))
    # In residue units of 1/p the two physical origins can vary
    # independently. Enumerate both assignments, using all ranks.
    def offsets(u,i,d):
        return i if i<u else (i-k if i>=u+k else d+(i-u))
    def fits(j,h):
        return all((offsets(a,i,j)-offsets(b,i,h))%p==0 for i in range(p+k))
    possible=any(fits(j,h) for j,h in product(range(p),repeat=2))
    assert unchanged==(abs(a-b)<=k)
    assert possible==(abs(a-b) in (0,k))
    # Reverse event order, starting with deletion.
    middle=top[:a]+top[a+k:]
    bottom=middle[:b]+[None]*k+middle[b:]
    if max(a,b)<=p-k:
        assert all(label in (None,i) for i,label in enumerate(bottom))==(a==b)
    return unchanged and a!=b,possible and a!=b

cases=prev['cases']
zeros=sum(check_grid(*c) for c in cases)
tests=[rank_run(p,k,a,b) for p in [7,11,13,17,19] for k in range(1,min(p,5))
       for a,b in product(range(p+1),repeat=2)]
u,v=map(sum,zip(*tests))
assert u>v>0 and zeros
print("Study 20.02. Rechecked",len(cases),"tilings and",sum(p for p,l,j in cases),
      "polygons with exact coordinates. Verified central membership, clips, four arm areas, direction and",
      zeros,"zero-width arms.")
print("Tested",len(tests),"ordered-interval inputs. Insertion first with unequal intervals and unchanged through ranks:",
      u,"of which",v,"pass the residue test. All surviving unequal pairs are adjacent.")
print("This is a regression check on intervals. No nonaligned tiling is inferred.")
