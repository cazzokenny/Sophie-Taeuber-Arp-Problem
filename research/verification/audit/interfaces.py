"""Independent finite tests of the grid and graph lemmas in Studies 04 and 05.
Run under CPython with assertions enabled. No Lean exports or shape catalogues.
"""
from collections import defaultdict, Counter
from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError('These tests require assertions.')

DIRS = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))

def test_grid(side):
    # Elementary triangles of x,y >= 0, x+y <= side. A mask bit keeps a wall.
    cells=[]
    for x in range(side):
        for y in range(side-x):
            cells.append(((x,y),(x+1,y),(x,y+1)))
            if x+y+2<=side:
                cells.append(((x+1,y+1),(x+1,y),(x,y+1)))
    loc=defaultdict(list)
    for i,t in enumerate(cells):
        for edge in combinations(sorted(t),2):
            loc[edge].append(i)
    seg=sorted(e for e,t in loc.items() if len(t)==2)
    ends=[loc[e] for e in seg]
    core={(i,j) for i in range(1,side) for j in range(1,side-i)}
    fans=[]
    for x,y in core:
        arms=[1<<seg.index(tuple(sorted(((x,y),(x+i,y+j))))) for i,j in DIRS]
        fans.append((sum(arms),[sum(g) for g in ((arms*2)[i:i+3] for i in range(6))]))
    def admissible(mask):
        return all(not (mask&f) or all(mask&t for t in gaps) for f,gaps in fans)
    @lru_cache(None)
    def tight(S):
        points=[(x,y,x+y) for k in S for x,y in cells[k]]
        limits=[(min(col),max(col)) for col in zip(*points)]
        return S==frozenset(k for k,t in enumerate(cells)
            if all(all(a<=v<=b for (a,b),v in zip(limits,(x,y,x+y))) for x,y in t))
    @lru_cache(None)
    def regions(mask):
        labels=list(range(len(cells)))
        for n,(i,j) in enumerate(ends):
            if not mask>>n&1:
                a,b=labels[i],labels[j]
                if a!=b:
                    labels=[a if k==b else k for k in labels]
        assert all((labels[i]!=labels[j])==bool(mask>>n&1) for n,(i,j) in enumerate(ends))
        out=tuple(frozenset(i for i,x in enumerate(labels) if x==v) for v in set(labels))
        assert all(tight(S) for S in out)
        return out
    def components(mask):
        while mask:
            part=mask&-mask
            old=0
            while old!=part:
                old=part
                for fan,_ in fans:
                    if part&fan:
                        part |= mask&fan
            yield part
            mask ^= part
    @lru_cache(None)
    def charge(t):
        tally=Counter(v for i,e in enumerate(seg) if t>>i&1 for v in e)
        internal={v for v in tally if v in core}
        spokes=sum(n for v,n in tally.items() if v not in core)
        nodes=sum(tally[v]>=3 for v in internal)
        links=t.bit_count()-len(internal)+nodes
        if nodes:
            assert spokes>=3
            assert 3*nodes<=2*links-spokes
        else:
            assert links==1 and spokes==2
        assert len(regions(t))==1+links-nodes
        return links-nodes
    kept=multi=shared=0
    for mask in range(1<<len(seg)):
        if not admissible(mask):
            continue
        kept+=1
        parts=tuple(components(mask))
        old=regions(mask)
        assert sum(charge(t) for t in parts)==len(old)-1
        if len(parts)>=2:
            multi+=1
            counts=Counter(v for t in parts for v in set(v for i,e in enumerate(seg) if t>>i&1 for v in e) if v not in core)
            shared+=any(v>1 for v in counts.values())
            for t in parts:
                assert all(sum(S<=T for T in regions(t))==1 for S in old)
    print('Triangle side',side,'masks',1<<len(seg),'admissible',kept,
          'multiple components',multi,'shared boundary sites',shared)
    assert multi>0 and shared>0

def test_graphs():
    hist=Counter()
    total=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for flags in product((0,1),repeat=len(pairs)):
            total+=1
            H=[set() for _ in range(n)]
            for (x,y),e in zip(pairs,flags):
                if e:
                    H[x].add(y)
                    H[y].add(x)
            if any(H[x]&H[y] for x,y in pairs if y in H[x]):
                continue
            reached={0}
            for _ in range(n):
                reached|=set().union(*(H[x] for x in reached))
            if len(reached)!=n:
                continue
            links=sum(flags)
            if any(2*links+r>=3*n and 1+links+r-n<=5 for r in range(3,6)):
                seq=tuple(sorted(map(len,H)))
                hist[seq]+=1
                if n==5:
                    assert len({tuple(sorted(x)) for x in H})==2
    assert hist=={(1,1):1,(1,1,2):3,(2,2,2,2):3,(2,2,2,3,3):10}
    print('Labelled simple graphs',total,'survivors before the geometric K2,3 test',sorted(hist.items()))

def test_fees():
    # Count triangles by their minimal x, y and z, independently of the area formula.
    tested=0
    for s in range(2,10):
        cells=[(x,y,x+y+t) for x,y,t in product(range(-s,s),range(-s,s),range(2)) if -s<=x+y+t<s]
        assert len(cells)==6*s*s
        for b in range(0,s):
            for a,c in combinations(range(1-s,s-b),2):
                tally=[0]*4
                for x,y,z in cells:
                    flags=(x<a and z<a+b,x>=c and z>=c+b,x>=a and y<b and z<c+b,x<c and y>=b and z>=a+b)
                    assert sum(flags)==1
                    tally[flags.index(True)]+=1
                u,v,h=a+s,s-b-c,s-b
                tip=lambda t:2*t*(t+s-h)-max(t-h,0)**2-max(t-s,0)**2
                roof=2*s*h+h*h-sum(t*t-max(t-h,0)**2 for t in [u,v])
                low=2*(s-a)*(s+b)-max(-a,0)**2-(s-c)**2+max(-b-c,0)**2
                assert tally==[tip(u),tip(v),low,roof]
                tested+=1
    print('Horizontal double Y placements, scales 2 through 9',tested)

if __name__=='__main__':
    test_graphs()
    test_fees()
    test_grid(4)
