"""Generate orientation-preserving witnesses for the numbered lists.

All original representatives keep their disk numbers. If no admissible
cyclic shift and inner permutation realizes a required mirror class, add
its mirror explicitly and run a new angle and arithmetic check on it.
"""
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
import json,sys,os,hashlib,itertools,subprocess as sp,tempfile
here=Path(__file__).resolve().parent
def require(p,msg):
    if not p:raise ValueError(msg)
def key(ws,p):
    def cycle(w):
        t=tuple(p[a] for a in w)
        i=t.index(min(t))
        return t[i:]+t[:i]
    return tuple(sorted(cycle(w) for w in ws))
def plans(k,r):
    for j in range(r):
        for last in itertools.permutations(range(r,k)):
            yield tuple((i+j)%r for i in range(r))+last
def line(k,r,ws):
    return str(k)+' '+str(r)+' '+' '.join(''.join(map(str,w)) for w in ws)
def digest(data):return hashlib.sha256(data).hexdigest()
def summary(k,r,ws):
    v=len(ws)
    return (4<=r<=k and (k!=7 or 5<=r) and v>=4 and
            (v!=4 or (k<9 and r==k)) and
            r+sum(max(0,len(w)-4) for w in ws)<=2*v and
            sum(map(len,ws))==2*(v+k-1)-r)
def prepare(src,dst):
    print('k r labelled filtered original extra covered representativeLinksSHA256')
    for k in (7,8,9):
        old=(dst/f'ordered{k}.txt').read_text().splitlines()
        counts=(here/f'counts{k}.txt').read_text().splitlines()
        require(len(old)==len(counts),'input counts')
        extras=[];origins=[]
        for r in range(4,k+1):
            seen={}
            def push(i,ws):
                for p in plans(k,r):seen.setdefault(key(ws,p),(i,p))
            base=[]
            for i,l in enumerate(old):
                a,b,*w=l.split()
                if int(b)!=r:continue
                u=[list(map(int,x)) for x in w]
                base.append((i,u));push(i,u)
            a=len(extras)
            for i,u in base:
                w=[[(-j)%r if j<r else j for j in reversed(t)] for t in u]
                if key(w,range(k)) not in seen:
                    push(len(old)+len(extras),w)
                    extras.append(line(k,r,w))
                    origins.append((i,int(counts[i].split()[3])))
            rows=[json.loads(x) for x in (src/f'{k}{r}.txt').read_text().splitlines()]
            msgs=[];kept=0
            for w in rows:
                i,p=seen[key(w,range(k))]
                keep=int(summary(k,r,w));kept+=keep
                msgs.append(' '.join(map(str,[keep,i,*p])))
            text=('\n'.join(msgs)+'\n').encode()
            (dst/f'plan{k}{r}.txt').write_bytes(text)
            print(k,r,len(rows),kept,len(base),len(extras)-a,len(set(int(x.split()[1]) for x in msgs)),digest(text),flush=True)
        (dst/f'extra{k}.txt').write_text(''.join(l+'\n' for l in extras))
        (dst/f'origin{k}.txt').write_text(''.join(f'{i} {n}\n' for i,n in origins))
        (dst/f'all{k}.txt').write_text(''.join(l+'\n' for l in old+extras))
        print('extra',k,len(extras),sum(n for _,n in origins),max(n for _,n in origins),flush=True)

def one(job):
    n,k,i,origin,line=job
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        p=Path(tmp)
        (p/'words').write_text(line+'\n')
        def run(mod,*a):
            return sp.run([root/mod,*a],cwd=p,stdout=sp.PIPE,stderr=sp.PIPE,check=True).stdout
        require(int(run('fast','words','angles'))==n,('mirror table count',k,i))
        run('suggest','words','angles','proofs')
        a=list(map(int,run('Stream','words','angles','proofs','left').split()))
        require(a[:4]==[0,k,int(line.split()[1]),n] and sum(a[4:8])==n,'mirror output')
        data=(p/'angles').read_bytes()
        rows=[(i,int(b),c) for u,b,c in (l.split() for l in (p/'left').read_text().splitlines())]
        require(len(rows)==a[7],'residual length')
        return (k,i,origin,*a[2:],digest((line+'\n').encode()+data)),rows

def execute():
    jobs=[]
    for k in (7,8,9):
        base=len((root/f'ordered{k}.txt').read_text().splitlines())
        for j,(u,v) in enumerate(zip((root/f'origin{k}.txt').read_text().splitlines(),
                    (root/f'extra{k}.txt').read_text().splitlines(),strict=True)):
            i,n=map(int,u.split());jobs.append((n,k,base+j,i,v))
    jobs.sort(reverse=True)
    print('order extraDisks full linear interval joint retained elementary')
    counts=[];left={k:[] for k in (7,8,9)}
    done=0
    with ThreadPoolExecutor(max_workers=int(os.environ.get('MIRROR_JOBS','3'))) as pool:
        tasks=[pool.submit(one,j) for j in jobs]
        for i,t in enumerate(as_completed(tasks),1):
            a,b=t.result()
            counts.append(a);left[a[0]].extend(b)
            done+=a[4]
            if i%25==0 or i==len(jobs):print(i,len(jobs),done,file=sys.stderr,flush=True)
    for k in (7,8,9):
        q=sorted(a for a in counts if a[0]==k)
        s=[sum(a[i] for a in q) for i in range(4,10)]
        require(len(left[k])==s[4],'total retained')
        txt=''.join(' '.join(map(str,a))+'\n' for a in q)
        (root/f'second{k}.txt').write_text(txt)
        lft=''.join(f'{i} {j} {code}\n' for i,j,code in sorted(left[k]))
        (root/f'more{k}.txt').write_text(lft)
        print(k,len(q),*s,digest(txt.encode()),digest(lft.encode()))
if __name__=='__main__':
    root=Path(sys.argv[2]).resolve()
    if sys.argv[1]=='plan':prepare(Path(sys.argv[3]).resolve(),root)
    elif sys.argv[1]=='run':execute()
    else:raise ValueError('plan DIR NUMBERED_LISTS or run DIR')
