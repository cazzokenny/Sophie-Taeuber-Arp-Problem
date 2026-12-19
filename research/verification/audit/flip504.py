"""Rebuild the disk census via face insertion and diagonal exchanges."""
from pathlib import Path
from collections import Counter,deque
from functools import cache
from runpy import run_path
import hashlib
reference=run_path(str(Path(__file__).parent/'original504/disks.py'))['generate']

def darts(F):
    for i,j in enumerate(F):
        yield F[i-1],j

def adjacency(T):
    d={}
    for F in T:
        for l in darts(F):
            assert l not in d
            d[l]=F
    return d

def rotate(F,v):
    i=F.index(v)
    return F[i:]+F[:i]

def canonical(T,r):
    # Distinguish boundary starts by the cyclic list of vertex face counts.
    # Use a depth-first walk and the sorted set of oriented face necklaces.
    d=adjacency(T)
    f=Counter(v for F in T for v in F)
    assert {k for k in d if k[::-1] not in d}=={(i,(i+1)%r) for i in range(r)}
    options=[tuple((s+step*i)%r for i in range(r)) for s in range(r) for step in (-1,1)]
    key=lambda o:tuple(f[i] for i in o)
    choice=min(map(key,options))
    answer=None
    for o in options:
        if key(o)!=choice:continue
        names={j:i for i,j in enumerate(o)}
        rev=o[:2] not in d
        pending=[o[:2]]
        done=set()
        result=[]
        while pending:
            e=pending.pop()
            F=d.get(e[::-1] if rev else e)
            if F is None or F in done: continue
            done.add(F)
            G=rotate(F[::-1] if rev else F,e[0])
            assert G[1]==e[1]
            for v in G:
                if v not in names:names[v]=len(names)
            H=tuple(names[v] for v in G)
            result.append(rotate(H,min(H)))
            pending.extend((b,a) for a,b in darts(G))
        assert len(result)==len(T)
        rep=tuple(sorted(result))
        if answer is None or rep<answer:answer=rep
    return answer

@cache
def triangulations(r,n):
    states=set()
    queue=deque()
    def insert(T):
        t=canonical(T,r)
        if t not in states:
            states.add(t)
            queue.append(t)
    if r==n:
        insert(tuple((0,j,j+1) for j in range(1,r-1)))
    else:
        for T in triangulations(r,n-1):
            for F in T:
                insert(tuple(G for G in T if G!=F)+tuple((i,j,n-1) for i,j in darts(F)))
    while queue:
        T=queue.popleft()
        d=adjacency(T)
        for (i,j),F in d.items():
            if i>=j or (j,i) not in d:continue
            G=d[j,i]
            a=rotate(F,i)[2]
            b=rotate(G,j)[2]
            if (a,b) in d or (b,a) in d:continue
            insert(tuple(H for H in T if H not in (F,G))+((a,i,b),(b,j,a)))
    return states

def polygons(r,n,tri):
    # Splitting a triangular dual edge into two directed darts lets us
    # remove that pair by walking the two remaining boundary arcs.
    states=set()
    queue=deque()
    def add(T):
        f=Counter(v for F in T for v in F)
        if any(f[i]<4 for i in range(r,n)):return
        if T not in states:
            states.add(T)
            queue.append(T)
    for t in tri:add(t)
    while queue:
        t=queue.popleft()
        d=adjacency(t)
        for (i,j),F in d.items():
            if i>=j or (j,i) not in d:continue
            G=d[j,i]
            H=rotate(G,i)[1:]+rotate(F,j)[1:]
            if len(H)>6 or len(set(H))!=len(H):continue
            add(canonical(tuple(K for K in t if K not in (F,G))+(H,),r))
    return states

for n in [5,9]:
    total=0
    for r in range(4,n+1):
        tri=triangulations(r,n)
        disks=polygons(r,n,tri)
        actual=list(reference(n,r))
        expected={canonical(t,r) for t in actual}
        assert len(expected)==len(actual) and expected==disks
        digest=hashlib.sha256(repr(sorted(disks)).encode()).hexdigest()
        print('k',n,'r',r,'triangulations up to symmetry',len(tri),'disks',len(disks),digest,flush=True)
        total+=len(disks)
    assert total=={5:4,9:1405}[n]
    print('Disk sets agree exactly at k',n,'count',total,flush=True)
