"""An independent readback of the rectangular and stepped layout certificates.
In the full distribution this also solves the original rotation equations.
No imports from the companion recovery program. Python 3.10 or later.
"""
from pathlib import Path
from itertools import combinations
from fractions import Fraction
from math import factorial, lcm
from collections import Counter, defaultdict
import re
import csv
import sys

V = Path(__file__).resolve().parents[1]
SRC = V / 'src' / 'Plus'
R = 1 << 80
ORDERS = range(5,24)

def read_tables():
    paths = sorted(SRC.glob('Step68Read*.lean'))
    assert len(paths) == 137
    for i,file in enumerate(paths):
        assert file.name == f'Step68Read{i:03}.lean'
        rows = re.findall(r'⟨(\d+),(\d+),(true|false),(\d+)⟩',file.read_text())
        assert len(rows) == (24 if i==136 else 32)
        for n,w,free,packed in rows:
            yield int(n),int(w),free=='true',int(packed)

def decode(n,packed):
    rects=[]
    for _ in range(n):
        corners=[]
        for _ in range(4):
            packed,i=divmod(packed,R)
            corners.append(i)
        rects.append(tuple(corners))
    assert not packed
    return rects

def inspect(n,rs):
    d=factorial(n)
    assert len(rs)==n
    for x,X,y,Y in rs:
        assert 0<=x<X<=d and 0<=y<Y<=d and n*(X-x)*(Y-y)==d*d
    for (x,X,y,Y),(u,U,v,V) in combinations(rs,2):
        assert min(X,U)<=max(x,u) or min(Y,V)<=max(y,v)
    # Each consecutive pair of distinct x coordinates defines a slab.
    levels=sorted({c for r in rs for c in r[:2]})
    assert levels[0]==0 and levels[-1]==d
    for a,b in zip(levels,levels[1:]):
        cursor=0
        for y,Y in sorted((y,Y) for x,X,y,Y in rs if x<=a<b<=X):
            assert y==cursor
            cursor=Y
        assert cursor==d
    w=len({X-x for x,X,y,Y in rs})
    assert w==len({Y-y for x,X,y,Y in rs}) and w<n
    free=len({r[:2] for r in rs})==n==len({r[2:] for r in rs})
    return w,free

def primal(graph,n,a,b,coords):
    # Unknown H[u,v] at each oriented edge. Going around one vertex
    # keeps one reading fixed and crossing an edge adds its exact drop.
    # Solve these equations directly, without constructing faces.
    rot=[[ord(q)-65 for q in s] for s in graph[:-1].split('!')]
    order=[a,b]+[q for q in range(len(rot)) if q not in (a,b)]
    x=dict(zip(order,map(int,coords.split()),strict=True))
    d=factorial(n)
    assert x[a]==0 and x[b]==d and sum(map(len,rot))==2*n+2
    edges=defaultdict(list)
    def eq(i,j,val):
        edges[i].append((j,val))
        edges[j].append((i,-val))
    for v,neighbors in enumerate(rot):
        for i,u in enumerate(neighbors):
            assert v in rot[u]
            eq((u,v),(v,neighbors[i-1]),0)
            if u<v:
                signed=-n if {u,v}=={a,b} else 1
                value,err=divmod(signed*d*d,n*(x[v]-x[u]))
                assert not err
                eq((u,v),(v,u),value)
    h={(a,b):0}
    stack=[(a,b)]
    while stack:
        i=stack.pop()
        for j,value in edges[i]:
            if j not in h:
                h[j]=h[i]+value
                stack.append(j)
            assert h[j]-h[i]==value
    assert len(h)==len(edges)==2*n+2
    y0=min(h.values())
    return sorted(tuple(sorted([x[u],x[v]])+sorted([h[u,v]-y0,h[v,u]-y0]))
                  for u,v in h if u<v and {u,v}!={a,b})

def original(calc):
    for n in ORDERS:
        f=calc/'raw'/f'exact-{n}-1.txt'
        for line,raw in enumerate(f.read_text().splitlines(),1):
            g,a,b,tail=raw.split(maxsplit=3)
            for seq,y in enumerate(tail.strip(' ;').split(';')):
                yield n,line,seq,primal(g,n,int(a),int(b),y)

def staircase(calc):
    text=(SRC/'Step68Nine.lean').read_text()
    vals=list(map(int,re.search(r'nine : Grid := ⟨([^⟩]+)',text)[1].split(',')))
    D,a,b,c,d,e,f,s,t,H,K=vals
    assert len(str(D))==2006
    cells=[(0,0,b,s),(0,s,a,H),(a,s,b,D),(a,D,c,H),(d,0,f,t),
           (e,t,f,K),(d,t,e,D),(c,D,e,K),(b,0,d,D)]
    assert len({X-x for x,y,X,Y in cells})==9
    assert all((X-x)*(Y-y)==D*D for x,y,X,Y in cells)
    for L,U,h in [(0,c,H),(c,d,K),(d,f,K)]:
        assert L<U
        for p,q in zip([0,a,b,c,d,e],[a,b,c,d,e,f]):
            if not L<=p<q<=U:continue
            y0=0
            for y,Y in sorted((y,Y) for x,y,X,Y in cells if x<=p<q<=X):
                assert y0==y
                y0=Y
            assert y0==h
    if calc:
        with (calc/'raw'/'nine.csv').open() as fp:
            r=csv.reader(fp)
            next(r)
            raw=[tuple(map(Fraction,row)) for row in r]
        assert lcm(*(q.denominator for row in raw for q in row))==D
        xmin=min(x for x,y,X,Y in raw)
        exact=[((x-xmin)*D,y*D,(X-xmin)*D,Y*D) for x,y,X,Y in raw]
        assert sorted(cells)==sorted(exact)
    print('Nine-tile step, 2006-digit scale, all vertical slabs verified.')

def run(calc=None):
    if calc:
        orig=original(calc)
        with (calc/'record-map.csv').open() as fp:
            idx=iter(list(csv.reader(fp))[1:])
    count=Counter()
    survivors=[]
    for n,w,free,k in read_tables():
        rs=decode(n,k)
        assert inspect(n,rs)==(w,free)
        count[n]+=1
        if free:survivors.append((n,w))
        if calc:
            m,line,seq,boxes=next(orig)
            row=next(idx)
            assert m==n and list(map(int,row[:3]))==[n,line,seq]
            assert row[-2:]==[str(w),str(free)] and sorted(rs)==boxes
            i,j=map(int,row[3:5])
            assert i<j and rs[i][1]-rs[i][0]==rs[j][1]-rs[j][0]
    assert sum(count.values())==4376 and survivors==[(20,10),(20,10),(22,18)]
    if calc:
        assert next(orig,None) is None and next(idx,None) is None
        print('All 4376 raw rotations and solutions matched, including manifest indices.')
    print('Order counts',sorted(count.items()))
    print('Verified 4376 packed layouts. Unaligned',survivors)
    staircase(calc)
    print('This checks the supplied list. Generation completeness is a separate statement.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O.')
    run(Path(sys.argv[1]) if len(sys.argv)>1 else None)
