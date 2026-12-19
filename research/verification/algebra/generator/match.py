from pathlib import Path as P
import sys,json,gzip,itertools,os
from collections import Counter,defaultdict
from hashlib import sha256
home=P(__file__).resolve().parent
v=P('verification')
data=v/'linear';cover=v/'cover'
u=home/'Minimum-Nine'
sys.path[:0]=[str(cover),str(u)]
from motions import unpack
from maps import first
def canonical(rows):
    pair={(a,b):i for i,w in enumerate(rows) for a,b,_,d in w}
    g=[{d:pair.get((b,a),-1) for a,b,_,d in w} for w in rows]
    def start(r):return first(tuple(-2 if d not in r else -1 if r[d]<0 else 0 for d in range(6)))
    opts=list(map(start,g));head=min(h for h,a in opts)
    def visit(i,order):
        q=[i];num={i:0};s=[]
        for j in q:
            for d in order:
                w=g[j].get(d,-2)
                if w<0:s.append(chr(65+w));continue
                if w not in num:num[w]=len(q);q.append(w)
                s.append(chr(65+num[w]))
        assert len(q)==len(rows)
        return ''.join(s),q,order
    return min(visit(i,order) for i,(h,L) in enumerate(opts) if h==head for order in L)
def work(k,r):
    l=home/f'rows/list{k}{r}.gz'
    key={z.strip():i for i,z in enumerate(gzip.open(l,'rt'))}
    active={int(z.split()[0]) for z in (cover/f'keys/{k}{r}.keys').read_text().splitlines()}
    disks=(data/f'ordered{k}.txt').read_text().splitlines()
    syms={tuple(z.split()[:2]) for z in (cover/f'sym{k}.txt').read_text().splitlines()}
    todo=defaultdict(list)
    for z in gzip.open(data/f'left{k}.txt.gz','rt'):
        i,t,c=z.split()
        if int(i) not in active or (i,t) in syms:continue
        h,q,o=canonical(unpack(disks[int(i)],c))
        todo[key[h]].append((int(i),int(t),c,q,o))
    tally=Counter();distinct=Counter();syscount=0
    with open(home/f'orig/{k}{r}.txt','w') as out:
        for j,z in enumerate(gzip.open(u/f'geo{k}_{r}.jsonl.gz','rt')):
            if j not in todo:continue
            kind,rec=json.loads(z)
            tally[kind]+=len(todo[j])
            distinct[kind]+=1
            if kind=='sign':syscount+=2**sum(not s for s,h in rec)
            print(j,kind,json.dumps(todo[j],separators=(',',':')),file=out)
    print(k,r,'tables',sum(tally.values()),dict(tally),'maps',sum(distinct.values()),dict(distinct),'systems',syscount,flush=True)
if __name__=='__main__':
    for k in (7,8):
        for r in range(5,k+1):work(k,r)
