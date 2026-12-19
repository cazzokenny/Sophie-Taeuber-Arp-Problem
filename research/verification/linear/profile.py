"""Cross-check the two arithmetic runs and tabulate the effect of v>=5."""
from pathlib import Path
from collections import Counter,defaultdict
import gzip,sys,json,hashlib
src=Path(__file__).resolve().parent
def load(name):
    f=src/name
    return (gzip.decompress(f.read_bytes()).decode() if name.endswith('.gz') else f.read_text()).splitlines()
def require(ok,why):
    if not ok:raise ValueError(why)
def run(k,root,labels):
    words=load(f'all{k}.txt')
    digits=[s.split()[2:] for s in words]
    stats=[]
    old=load(f'ordered{k}.txt')
    require(old==words[:len(old)],'base words')
    for i,line in enumerate(load(f'counts{k}.txt')+load(f'second{k}.txt')):
        a,b,*w=line.split()
        require((int(a),int(b))==(k,i),'disk numbering')
        if i>=len(old):w=w[1:]
        r,n,l,t,j,u,e=map(int,w[:-1])
        require(n==l+t+j+u and int(words[i].split()[1])==r,'arithmetic counts')
        stats.append((n,l,t,j,u))
    require(len(words)==len(stats),'disk count')
    suffix='.txt' if k==9 else '.txt.gz'
    left=load('left'+str(k)+suffix)+load('more'+str(k)+suffix)
    endpoints=set()
    samples=Counter()
    for x in left:
        i,t,c=x.split()
        i,t=int(i),int(t)
        require(0<=i<len(stats) and 0<=t<stats[i][0] and (i,t) not in endpoints,'repeated or invalid table')
        require(len(c)==2*sum(map(len,digits[i])),'code length')
        samples[i]+=1
        endpoints.add((i,t))
    require(all(samples[i]==row[-1] for i,row in enumerate(stats)),'residual counts')
    if k==9:
        require([(x.split()[0:2]) for x in left]==[x.split()[0:2] for x in load('transports.txt')+load('mirrors.txt')],'match order')
    total=Counter()
    stages=defaultdict(set)
    def report(r,x):
        def sums(q):return [sum(stats[i][j] for i in q) for j in range(5)]
        print(k,r,x[0],x[1],x[2],x[3],len(stages[r]),*sums(stages[r]))
    for r in range(4,k+1):
        file=f'{k}{r}.txt'
        rows=(labels/file).read_text().splitlines()
        plans=(root/('plan'+file)).read_bytes()
        meta=next(t.split() for t in load('maps.log') if t.startswith(f'{k} {r} '))
        require(hashlib.sha256(plans).hexdigest()==meta[-1],'changed plan')
        tally=Counter()
        for s,t in zip(rows,plans.splitlines(),strict=True):
            keep,i,*p=map(int,t.split())
            n=len(json.loads(s))
            require(n==len(digits[i]),'length under transport')
            tally[0]+=1
            if keep:
                tally[1]+=1
                require(n>=4,'small diagram')
                if n==4:tally[2]+=1
                else:
                    tally[3]+=1
                    stages[r].add(i)
                    stages['total'].add(i)
        require([tally[0],tally[1]]==list(map(int,meta[2:4])),'label total')
        report(r,tally)
        total+=tally
    report('total',total)
    if k==7:
        require([s for s in left if len(digits[int(s.split()[0])])==4]==['10 13 22110234222513222402222402'],'exceptional pair')
    require([s for s in left if int(s.split()[0]) not in stages['total']]==([] if k!=7 else ['10 13 22110234222513222402222402']),'unaccounted residual')
if __name__=='__main__':
    print('k rim numbered first four final representatives tables direct single joint pendingOrMatched')
    for k in (7,8,9):run(k,Path(sys.argv[1]),Path(sys.argv[2]))
