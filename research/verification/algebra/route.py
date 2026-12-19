"""Order the non-linear certificates by the actual traversal from Lean."""
from direct import order,home,cover
from pathlib import Path
from collections import defaultdict, Counter
import lzma,sys

def make(d,k):
    ids,words=order(k)
    table={}
    def put(i,c,t):
        assert (i,c) not in table
        table[i,c]=t
    for line in (cover/f'sym{k}.txt').read_text().splitlines():
        i,j,c,*_=line.split()
        if int(i) in ids:put(int(i),c,'S')
    if k==8:
        for s in (home/'fixed.txt').read_text().splitlines()[:22]:
            _,_,i,j,c,g=s.split()
            put(int(i),c,'S')
    with lzma.open(home/f'traces{k}.xz','rt') as f:
        for s in f:
            _,_,i,j,c,g,t=s.split(' ',6)
            put(int(i),c,t.rstrip())
    route=defaultdict(list)
    for s in (d/f'orders{k}').read_text().splitlines():
        i,orig,t,c=s.split()
        route[int(i)].append((int(t),table.pop((int(i),c))))
    assert not table
    assert set(route)<=set(ids)
    counts=Counter()
    with (d/f'route{k}').open('w') as f:
        for i in ids:
            print(i,file=f)
            assert route[i]==sorted(route[i])
            for t,w in route[i]:
                print(w,file=f)
                counts['stored' if w=='S' else 'chart']+=1
    print(k,len(ids),counts['stored'],counts['chart'])
if __name__=='__main__':
    for k in map(int,sys.argv[2:]):make(Path(sys.argv[1]),k)
