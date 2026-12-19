"""Generate disks dual to subdivisions, up to dihedral relabeling."""
from functools import cache
from collections import Counter
import sys

def edges(face):
    return zip(face,face[1:]+face[:1])

@cache
def tri(r,g):
    # outer vertices 0,...,r-1. Remove the triangle at (r-1,0).
    if r==2:return ((),) if not g else ()
    out=[]
    if g:
        for q in tri(r+1,g-1):
            if not any(0 in f and r-1 in f for f in q):
                out.append(((r-1,0,r),)+q)
    for k in range(1,r-1):
        for h in range(g+1):
            for l in tri(k+1,h):
                left=tuple(tuple((x if x<=k else r+x-k-1) for x in f) for f in l)
                for t in tri(r-k,g-h):
                    right=tuple(tuple((x+k if x<r-k else x+k+h) for x in f) for f in t)
                    out.append(((r-1,0,k),)+left+right)
    return tuple(out)

def index(faces):
    return {e:f for f in faces for e in edges(f)}
def canonical(r,faces):
    best=None
    for rev in (1,-1):
        inner=index(faces if rev==1 else [f[::-1] for f in faces])
        for s in range(r):
            num={(s+rev*t)%r:t for t in range(r)}
            seen=set()
            q=[(s,(s+rev)%r)]
            rec=[]
            for e in q:
                f=inner.get(e)
                if not f or f in seen:continue
                seen.add(f)
                i=f.index(e[0])
                u=f[i:]+f[:i]
                for a in u:
                    if a not in num:num[a]=len(num)
                rec.append(tuple(num[a] for a in u))
                for a,b in edges(u):q.append((b,a))
            assert len(seen)==len(faces)
            z=tuple(rec)
            if best is None or z<best:best=z
    return best
def simple(r,K,faces):
    deg=[0]*K
    for f in faces:
        for v in f:deg[v]+=1
    return all(d>=4 for d in deg[r:])
def generate(K,r):
    us={canonical(r,q) for q in tri(r,K-r) if simple(r,K,q)}
    while us:
        nxt=set()
        for fs in sorted(us):
            yield fs
            ids=index(fs)
            for (a,b),f in ids.items():
                if a>=b:continue
                t=ids.get((b,a))
                if not t or len(f)+len(t)>8 or len(set(f)&set(t))!=2:continue
                i,j=f.index(b),t.index(a)
                merged=(f[i:]+f[:i])[:-1]+(t[j:]+t[:j])[:-1]
                new=tuple(z for z in fs if z!=f and z!=t)+(merged,)
                if simple(r,K,new):nxt.add(canonical(r,new))
        us=nxt

def write(K,r,fs,out):
    print(K,r,len(fs),*(val for f in fs for val in (len(f),*f)),file=out)
if __name__=='__main__':
    for K in map(int,sys.argv[1:]):
        with open(f'disk{K}.txt','w') as out:
            for r in range(K,3,-1):
                L=list(generate(K,r))
                print(K,r,len(tri(r,K-r)),len(L),Counter(map(len,L)),flush=True)
                for fs in L:write(K,r,fs,out)
