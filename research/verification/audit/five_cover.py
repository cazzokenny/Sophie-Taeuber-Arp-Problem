"""An independent bit-parallel proof of the finite covering implication in Study 01.
Reads terminal implications only. No branch files or discovery programs."""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from math import factorial
from collections import Counter
import re
if not __debug__: raise RuntimeError("Assertions required")
base=Path(__file__).resolve().parents[1]/'src'/'Plus'
vertices=range(5)
def labels(line):
    return [(ord(a)-97,ord(b)-97,int(d)) for d,a,b in re.findall(r': R ([0-5]) ([a-e]) ([a-e])\)',line)]
def images(pattern):
    for perm in permutations(vertices):
        for r,t in product(range(6),(1,-1)):
            pts=[]
            for i,j,d in pattern:
                x,y=perm[i],perm[j]
                pts.append((x,y,(r+t*d)%6) if x<y else (y,x,(r+t*d+3)%6))
            yield tuple(sorted(pts))
rules=[set() for i in range(3)]
fork=(base/'FiveFork.lean').read_text()
for w in re.findall(r'theorem (?:cut[12]|tri[23]|loop[345]) (.*?) : False',fork,re.S):
    p=labels(w);assert p
    rules[0].update(images(p))
walls={}
for f in base.glob('FiveWall*.lean'):
    for j,line in re.findall(r'theorem wall(\d+) (.*?) : False',f.read_text(),re.S):
        walls[int(j)]=labels(line)
assert len(walls)==131
for p in walls.values():
    rules[1].update(images(p))
words=re.findall(r'\| end\d+ (.*)',(base/'FiveCases.lean').read_text())
assert len(words)==74
for w in words:
    p=labels(w);assert len(p)==10
    rules[2].update(images(p))
print("Distinct terminal images after relabelling and dihedral action",list(map(len,rules)),flush=True)
# The four directions from vertex zero can be sorted by permuting its neighbours.
# Retain one sorted multiset from each orbit of the six directions.
def orbit(s):
    return {tuple(sorted((d*t+r)%6 for d in s)) for t in [1,-1] for r in range(6)}
def weight(s):
    m=24
    for c in Counter(s).values():m//=factorial(c)
    return m*len(orbit(s))

# For a fixed star, bit j codes one assignment of the six remaining pairs.
N=6**6
allbits=(1<<N)-1
A={}
for k,(i,j) in enumerate(combinations(range(1,5),2)):
    n=6**k
    block=((1<<n)-1)*(allbits//((1<<(6*n))-1))
    for d in range(6):
        A[i,j,d]=block<<(d*n)
        A[j,i,(d+3)%6]=A[i,j,d]
T=0
account=[0,0,0]
stars=0
for star in combinations_with_replacement(range(6),4):
    if star!=min(orbit(star)):continue
    stars+=1
    B=A.copy()
    for i,c in enumerate(star,1):
        for d in range(6):
            B[0,i,d]=B[i,0,(d+3)%6]=allbits if c==d else 0
    for m in vertices:
        for i,j in permutations([a for a in vertices if a!=m],2):
            for d in range(6):
                B[i,j,d] |= B[i,m,d] & B[m,j,d]
    count=weight(star)
    T+=count*N
    left=allbits
    for z,group in enumerate(rules):
        before=left.bit_count()
        for rule in group:
            bits=left
            for edge in rule:
                bits &= B[edge]
                if not bits:break
            if bits:left ^= bits
            if not left:break
        account[z]+=count*(before-left.bit_count())
    assert left==0,(star,left.bit_count())
assert T==6**10 and sum(account)==T
print("Star orbits",stars,"assignments per orbit representative",N)
print("Full labelled assignments by first applicable family (geometry, area, residual)",account)
print("All",T,"words covered. No branch of FiveTree used.")

# Independent rational upper bounds on the 131 area leaves. The side lengths
# in each cyclic walk determine the area by the signed shoelace formula.
import json
from math import isqrt
from fractions import Fraction
sheets=json.loads(Path(__file__).with_name('five_walls.json').read_text())
assert len(sheets)==len(walls)
walk=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def area(edges):
    x=y=A=0
    for n,(u,v) in zip(edges,walk):
        A+=n*(x*v-y*u)
        x,y=x+n*u,y+n*v
    assert (x,y)==(0,0)
    return A
scale=10**6
minslack=None
pairs=[(i,j) for j in range(5) for i in range(j)]
for n,(weights,rows) in enumerate(sheets):
    assert len(rows)==5 and len(weights)==10 and min(weights)>=0
    assert all(len(z)==6 and min(z)>=0 for z in rows)
    rest=[a[:] for a in rows]
    terms={(x,y):r for x,y,r in walls[n]}
    assert len(terms)==len(walls[n])
    for w,(i,j) in zip(weights,pairs):
        if not w:continue
        d=terms[i,j]
        rest[i][d]-=w
        rest[j][(d+3)%6]-=w
    assert min(min(z) for z in rest)>=0
    bound=0
    for row in rows:
        a=area(row)
        assert a>=0
        if a==0:
            assert row[:3]==row[3:]
        bound+=isqrt(6*a*scale**2//5)
    slack=Fraction(bound,scale)-sum(map(sum,rest))
    assert slack>0,(n,slack)
    if minslack is None or slack<minslack:minslack=slack
print("131 independent weighted tangent contradictions. Smallest strict margin per unit side",minslack)
