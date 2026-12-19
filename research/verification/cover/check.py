"""Independent checks of the orbit census and the two direction orders.

Use python3 -B check.py for the stored data or add --derive to regenerate
the symmetry witnesses. Supplying numbered and link directories also
cross-checks the active representatives against the earlier program.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
from motions import cases,unpack,home,data
import ast,json,re,sys
from hashlib import sha256

def require(b,msg):
    if not b:raise ValueError(msg)
def lines(p):return p.read_text().splitlines()
def orderings(k,r):
    for j in range(r):
        for p in permutations(range(r,k)):
            yield tuple((i+j)%r for i in range(r))+p
def rotate(word,perm):
    w=tuple(perm[i] for i in word)
    i=w.index(min(w))
    return w[i:]+w[:i]
def reflected(words,r):
    return tuple(tuple((-i)%r if i<r else i for i in reversed(w)) for w in words)
def disk(s,k):
    h,r,*w=s.split()
    a=tuple(tuple(map(int,x)) for x in w)
    require(int(h)==k and all(len(set(z))==len(z)>=3 and max(z)<k for z in a),'disk words')
    return int(r),a
def literal(k,r,w):
    v=[list(t) for t in w]
    return f'⟨{r},{k},({v[0][0]},{v[0][1]}),{v[0]},{v[1:]}⟩'
def digits(rows):
    return '['+','.join('['+','.join('⟨%d,%d,%d,%d⟩'%u for u in s)+']' for s in rows)+']'

def main(args):
    derive='--derive' in args
    folders=[Path(t) for t in args if t!='--derive']
    require(len(folders) in [0,2],'expected numbered and link directories')
    profile={tuple(map(int,t[:2])):list(map(int,t[2:])) for t in map(str.split,lines(data/'profile.log')[1:]) if t[1]!='total'}
    computed=[z.split() for z in lines(home/'keys.log')]
    positions={}
    f=home/'positions.log'
    for line in lines(f)[1:]:
        k,i,t,l,j,p,c=line.split()
        require((k,i,t) not in positions,'duplicate position')
        positions[k,i,t]=(l,j,p,c)
    print('k r oriented preferred tables direct single joint residual symmetric remaining')
    for k in (7,8,9):
        original=lines(data/f'ordered{k}.txt')
        allwords=lines(data/f'all{k}.txt')
        require(allwords[:len(original)]==original,'base order')
        records=[disk(s,k) for s in allwords]
        lookup={t:i for i,t in enumerate(records)}
        require(len(records)==len(lookup),'repeated disk')
        counts=[]
        for i,line in enumerate(lines(data/f'counts{k}.txt')+lines(data/f'second{k}.txt')):
            a,b,*w=line.split()
            if i>=len(original):w=w[1:]
            r,n,d,s,j,u,e=map(int,w[:-1])
            require((int(a),int(b),r,n)==(k,i,records[i][0],d+s+j+u),'table row')
            counts.append([n,d,s,j,u])
        require(len(counts)==len(records),'counts size')
        literal_cases=[]
        for p in sorted(home.glob(f'Stabilizer{k}Part*.lean')):
            literal_cases+= [l.strip().rstrip(',') for l in lines(p) if l.startswith(' ⟨')]
        raw=lines(home/f'sym{k}.txt')
        if derive:require(raw==[' '.join(row) for row in cases(k)],'witness search')
        syms=Counter()
        for row,term in zip(raw,literal_cases,strict=True):
            a,b,code,j,p=row.split()
            i=int(a)
            rows=unpack(allwords[i],code)
            perm=list(map(int,p))
            t=next(h for h,x in enumerate(perm) if h<x)
            require(term==f'⟨{i},{b},{perm},{j},{t},{perm[t]},{digits(rows)}⟩','witness not equal to Lean data')
            idx,j2,p2,c2=positions.pop((str(k),a,b))
            require((j,p,code)==(j2,p2,c2) and 0<=int(idx)<counts[i][0] and int(b)<counts[i][0],'traversal check')
            syms[i]+=1
        selected=[]
        total=Counter()
        for r in range(4,k+1):
            stats=profile[k,r]
            order=list(orderings(k,r))
            ids=[];keys=[]
            for line in lines(home/'keys'/f'{k}{r}.keys'):
                a,b=line.split(' ',1)
                i=int(a)
                t,words=records[i]
                key=tuple(map(tuple,json.loads(b)))
                require(t==r and key==min(tuple(sorted(rotate(w,p) for w in words)) for p in order),'canonical key')
                ids.append(i);keys.append(key)
            require(keys==sorted(set(keys)) and len(keys)==stats[4],'orbit count')
            x=computed.pop(0)
            require(x[:4]==list(map(str,[k,r,len(order),stats[3]])) and int(x[4])>=len(ids) and x[5:]==[str(len(ids)),'0'],'runtime count')
            if folders:
                active=set()
                plans=folders[1]/f'plan{k}{r}.txt'
                sha=next(t.split()[-1] for t in lines(data/'maps.log') if t.startswith(f'{k} {r} '))
                require(sha256(plans.read_bytes()).hexdigest()==sha,'label transport digest')
                for z,t in zip(lines(folders[0]/f'{k}{r}.txt'),lines(plans),strict=True):
                    keep,i,*rest=map(int,t.split())
                    if keep and len(json.loads(z))>=5:active.add(i)
                require(set(ids)==active,'regenerated active set')
            require([sum(counts[i][j] for i in ids) for j in range(5)]==stats[5:],'all tables')
            for i in ids:
                if i>=len(original):
                    m=lookup[r,reflected(records[i][1],r)]
                    require(m<len(original) and m in ids and counts[i][0]==counts[m][0],'mirror partner')
            base=[i for i in ids if i<len(original)]
            selected+=base
            if k<9:
                disk_file=home/f'Atlas{k}{r}Data.lean'
                require([l.strip().rstrip(',').removesuffix(']') for l in lines(disk_file) if l.startswith('  ⟨')]==[literal(k,*records[i]) for i in sorted(ids)],'oriented list')
            t=[len(ids),len(base)]+[sum(counts[i][j] for i in base) for j in range(5)]+[sum(syms[i] for i in base)]
            t.append(t[-2]-t[-1])
            total.update(dict(enumerate(t)))
            print(k,r,*t)
        out=[total[i] for i in range(9)]
        print(k,'total',*out)
        require(list(map(int,(home/'keys'/f'base{k}.ids').read_text().split()))==selected,'preferred order')
        require(computed.pop(0)==[str(k),'kept',str(out[0]),str(out[1]),'0'],'preferred count')
        if k<9:
            name={7:'Seven',8:'Eight'}[k]
            a=[l.strip().rstrip(',').removesuffix(']') for l in lines(home/f'Basis{name}.lean') if l.startswith('  ⟨')]
            require(sorted(a)==sorted(literal(k,*records[i]) for i in selected),'Lean basis')
    require(not positions and not computed,'unconsumed rows')

if __name__=='__main__':main(sys.argv[1:])
