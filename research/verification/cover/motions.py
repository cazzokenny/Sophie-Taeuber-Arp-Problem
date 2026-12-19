from collections import Counter
from pathlib import Path
import gzip,sys
home=Path(__file__).resolve().parent
data=home.parent/'linear'
def unpack(t,code):
    k,r,*ws=t.split()
    assert len(code)==2*sum(map(len,ws))
    rows=[]
    for word in ws:
        n=len(word)
        vals=list(map(int,word))
        g=list(map(int,code[:n]));ds=list(map(int,code[n:2*n]))
        code=code[2*n:]
        assert sum(g)==6 and all(0<e<=3 for e in g) and all(0<=v<6 for v in ds)
        assert all((ds[i]-ds[i-1])%6==g[i] for i in range(n))
        rows.append(list(zip(vals,vals[1:]+vals[:1],g,ds)))
    return rows[::-1]
def witness(k,rows):
    arcs={(a,b,d) for row in rows for a,b,g,d in row}
    arcs.update([(b,a,(d+3)%6) for a,b,d in arcs])
    out=[[(b,d) for a,b,d in arcs if a==i] for i in range(k)]
    sig=[sorted(d for _,d in z) for z in out]
    target=sorted(sig)
    for j in [3,1,2,4,5,6,7,8,9,10,11,0]:
        perm=[(d-j if j<6 else 4+j-d)%6 for d in range(6)]
        pat=[sorted(perm[d] for d in l) for l in sig]
        if sorted(pat)!=target:continue
        pre=[[i for i in range(k) if sig[i]==p] for p in pat]
        order=sorted(range(k),key=lambda i:(len(pre[i]),-len(out[i])))
        f=[None]*k
        def go(n):
            if n==k:
                if any(i<a for i,a in enumerate(f)):return list(f)
                return
            a=order[n]
            for y in pre[a]:
                if y in f:continue
                if any(f[b]!=None and (y,f[b],perm[d]) not in arcs for b,d in out[a]):continue
                f[a]=y
                z=go(n+1)
                if z:return z
                f[a]=None
        z=go(0)
        if z:return j,z
def cases(k):
    disks=(data/f'all{k}.txt').read_text().splitlines()
    active={int(l.split()[0]) for r in range(4,k+1) for l in (home/f'keys/{k}{r}.keys').read_text().splitlines()}
    num=0;cc=Counter()
    for src in ['left','more']:
        for l in (gzip.open(data/f'{src}{k}.txt.gz','rt') if k<9 else open(data/f'{src}{k}.txt')):
            a,b,code=l.split()
            if int(a) not in active:continue
            num+=1
            rows=unpack(disks[int(a)],code)
            result=witness(k,rows)
            if result:
                j,f=result;cc[j]+=1
                yield (a,b,code,str(j),''.join(map(str,f)))
    print(k,num,sum(cc.values()),cc)
