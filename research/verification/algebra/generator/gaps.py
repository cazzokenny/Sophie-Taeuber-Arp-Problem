from match import *
from geometry import model,normal,system,unpack as graph
import numpy as np
def load(k,r):
    need={int(z.split()[0]):json.loads(z.split(' ',2)[2]) for z in (home/f'orig/{k}{r}.txt').read_text().splitlines()}
    for j,(line,f) in enumerate(zip(gzip.open(home/f'rows/list{k}{r}.gz','rt'),gzip.open(u/f'geo{k}_{r}.jsonl.gz','rt'))):
        if j not in need:continue
        h=tuple(tuple(ord(x)-65 for x in line[i:i+6]) for i in range(0,len(line.strip()),6))
        tag,rec=json.loads(f)
        yield j,h,need[j],tag,rec
def gap(k,r):
    C=Counter();unknown={}
    for j,h,items,kind,rec in load(k,r):
        if kind!='sign':continue
        J,den,st,B,W,R,ar=model(graph(h),k);assert den==1
        for signs in itertools.product(*([i] if i else [-1,1] for i,z in rec)):
            L=[tuple(z) for z in st]+[tuple(z) for z in ar]+[tuple((normal(d)@J[i])*s) for (i,d),s in zip(R,signs)]
            L+=[(0,)*(J.shape[2]-1)+(1,)]
            ls=set(L)
            def known(z):
                if not any(z):return 'zero'
                if tuple(z) in ls:return 'one'
                if tuple(-z) in ls:return 'neg'
                if any(tuple(z-p) in ls for p in L):return 'two'
                if any(tuple(-z-p) in ls for p in L):return 'neg2'
                return 'other'
            for i,b in enumerate(B):
                for m in range(6):
                    d=b[(m+1)%6]+b[(m+5)%6]-b[m]
                    s=known(d);C[s]+=1
                    if s=='other':unknown.setdefault((j,i,m),(d.tolist(),W[i],signs))
    print(k,r,C,len(unknown),list(unknown.items())[:2],flush=True)
if __name__=='__main__':
 for k in (7,8):
    for r in range(5,k+1):gap(k,r)
