"""Cross-check indices and literals without invoking the expensive arithmetic replay.
Use run.sh for the actual Lean certificate checks."""
import ast, gzip, lzma, sys, re, hashlib
from collections import Counter, defaultdict
from pathlib import Path
from direct import home as a, data, cover, order
from trace import parse,split
sys.path.insert(0,str(cover))
from motions import unpack
if not __debug__:raise SystemExit('Use Python without -O')
def literal(x):
    return '['+','.join('['+','.join('⟨%d,%d,%d,%d⟩'%t for t in row)+']' for row in x)+']'
def item(k,r,i,t,c):
    w=(data/f'all{k}.txt').read_text().splitlines()[i]
    assert list(map(int,w.split()[:2]))==[k,r]
    return f'⟨{k},{r},{i},{t},'+literal(unpack(w,c))+'⟩'
def code(s):
    k,r,i,t,c,j=s.split()
    return int(k),int(r),int(i),int(t),c,int(j)
def readProof(m):
    s=(a/(m+'.lean')).read_text()
    x=s.split('def item : Input := ')[1].splitlines()[0]
    v=ast.literal_eval(s.split('def data : Tape := ')[1].split(']')[0]+']')
    return x,v,s

with lzma.open(a/'systems.xz','rt') as f:
    rows=[s.strip() for s in f]
labels=[];types=[];degree=digits=0
for s in rows:
    name,kind,ms,ns,ds,js,steps,q,rest=s.split(' ',8)
    labels.append(name);types.append(kind)
    m,n,d,b,t=map(int,[ms,ns,ds,q,steps])
    u=rest.split()
    assert sorted(map(int,u[:m]))==list(range(m))
    p=m+n*(m+1)*(m+2)//2+d+2*t
    total=0
    for _ in range(b):
        z=int(u[p+1]);assert z>0 and int(u[p+z+1])
        digits=max(digits,max(len(s.lstrip('-')) for s in u[p+2:p+2+z]))
        p+=z+2
        total+=z-1
    degree=max(degree,total)
    assert p==len(u)
assert len(set(labels))==len(rows)==16597
assert labels==sorted(labels) and Counter(types)==dict(mat=15570,uni=1005,pos=22)
print('Bank',len(rows),'mat',types.count('mat'),'uni',types.count('uni'),'pos',types.count('pos'),'max-degree',degree,'max-coefficient-digits',digits)
raw=(a/'original.log').read_text().splitlines()
assert sum(int(s.split()[-6]) for s in raw if s.startswith('PASS pieces '))==366205
assert sum(int(s.split()[-1]) for s in raw if s.startswith('PASS pieces '))==len(rows)
assert raw[-1]=='PASS all 16597 systems. Lex systems 22 rational tuples 25'
assert Counter(s.split()[2] for s in raw if s.startswith('PASS lex '))==Counter(n for n,t in zip(labels,types) if t=='pos')
assert sum(int(s.split()[-1]) for s in raw if s.startswith('PASS lex '))==25
for k in range(5,9):
    print('Order',k,'system count',sum(s.startswith(str(k)+'_') for s in labels))
fixed=list(map(code,(a/'fixed.txt').read_text().splitlines()))
assert len(fixed)==26
hard={}
for i,h in enumerate(fixed):
    x,t,s=readProof(f'Strict{i:02d}')
    assert x==item(*h[:5]) and ('twin' if i<22 else 'cut')+' (l:=data)' in s
    hard[h]=t
samples={}
for i in range(9):
    x,v,s=readProof(f'ChartProof{i:02d}')
    db=ast.literal_eval(s.split('def entries : Store := ')[1].split('theorem')[0].strip())
    for key,t in db:assert t==list(map(int,rows[key].split()[2:]))
    assert parse(v)[0]==[key for key,t in db]
    samples[tuple(v)]=x
assert len(samples)==9
unary={}
for f in sorted(a.glob('UnaryRows*.lean')):
    src=f.read_text()
    cores={int(j):ast.literal_eval('('+c+')') for j,c in re.findall(r'^def core(\d+) : Core := ⟨(.+)⟩$',src,re.M)}
    families=re.findall(r'^def slots(\d+) : List Slot := (\[.*?\])\ntheorem',src,re.M|re.S)
    assert set(cores)=={int(j) for j,_ in families}
    for j,items in families:
        m,pivot,var,fac=cores[int(j)]
        size=(m+1)*(m+2)//2
        assert size==len(pivot)
        def unpacked(t):
            assert t>=0 and t<256**size
            return [t//256**i%256-128 for i in range(size)]
        for key,u,v in ast.literal_eval(items):
            assert key not in unary
            L=list(map(unpacked,u))+[pivot]+list(map(unpacked,v))
            unary[key]=[m,len(L),0,var,1,len(fac),*range(m),*sum(L,[]),-2,len(u)]
            for p,co in fac:unary[key].extend([p,len(co),*co])
assert len(unary)==996
for f in sorted(a.glob('Elim??.lean')):
    r=f.read_text().split('def record : Nat × Chart99.Tape := ')[1].split('theorem')[0].strip()
    key,t=ast.literal_eval(r)
    assert key not in unary
    unary[key]=t
assert len(unary)==1005 and set(unary)=={i for i,x in enumerate(types) if x=='uni'}
assert all(t==list(map(int,rows[i].split()[2:])) for i,t in unary.items())
print('Compared all 1005 unary certificates, every coefficient, instruction, permutation and factor.')
print('Disjointness and trace inventory')
print('k r tables area twins cut map-ids system-ids leaf-visits forced-signs splits')
seen=set();hit=set();report=[];usage=Counter()
for k in (7,8):
    ids,words=order(k)
    allwords=(data/f'all{k}.txt').read_text().splitlines()
    assert allwords[:len(words)]==words
    old={}
    with gzip.open(data/f'left{k}.txt.gz','rt') as f:
        for line in f:
            i,t,c=line.split();i=int(i)
            if i not in ids:continue
            assert (i,c) not in old
            old[i,c]=int(t)
    ordered=lzma.open(a/f'order{k}.xz').read()
    assert hashlib.sha256(ordered).hexdigest()==(a/'direct.log').read_text().splitlines()[k-6].split()[-1]
    positions={};seq={};same=0
    for s in ordered.decode().splitlines():
        i,t,j,c=s.split();i,t,j=map(int,(i,t,j))
        assert old[i,c]==t and (i,j) not in positions and (i,c) not in seq
        positions[i,j]=c;seq[i,c]=j;same+=t==j
    assert old.keys()==seq.keys()
    states={};syms=[];spec=Counter();charts=Counter()
    for s in (cover/f'sym{k}.txt').read_text().splitlines():
        i,t,c,*_=s.split();i,t=int(i),int(t)
        syms.append(literal(unpack(allwords[i],c)))
        if i in ids:
            assert old[i,c]==t and (i,c) not in states
            states[i,c]='sym';spec[i]+=1
    symlit=[l[l.index('[[⟨'):].rstrip(',')[:-1] for f in sorted(cover.glob(f'Stabilizer{k}Part*.lean')) for l in f.read_text().splitlines() if l.startswith(' ⟨')]
    assert symlit==syms
    maps=defaultdict(set);sysids=defaultdict(set);tally=defaultdict(Counter)
    def add(h,kind):
        q,r,i,t,c,g=h
        assert q==k and old[i,c]==t and (i,c) not in states
        assert int(words[i].split()[1])==r
        states[i,c]=kind;maps[r].add(g);tally[r][kind]+=1
    if k==8:
        for h in fixed[:22]:
            add(h,'twins');spec[h[2]]+=1
    with lzma.open(a/f'traces{k}.xz','rt') as f:
        for line in f:
            h,u=split(line)
            _,r,i,j,c,g=h
            keys,t=parse(u)
            add(h,'area' if keys else 'cut')
            if not keys:
                assert h in fixed[22:] and hard[h]==u
            if tuple(u) in samples:
                assert samples.pop(tuple(u))==item(*h[:5])
            charts[i]+=1
            for j in keys:
                assert labels[j].startswith(f'{k}_{r}_{g}_')
                sysids[r].add(j);usage[types[j]]+=1
            tally[r].update(dict(leaves=t[0],forced=t[1],splits=t[2]))
    assert len(states)==len(old)
    counts=(data/f'counts{k}.txt').read_text().splitlines()
    for i in ids:
        n,index,r,total,linear=map(int,counts[i].split()[:5])
        assert index==i
        assert k==n and total==linear+spec[i]+charts[i]
        report.append(f'PASS {k} {r} {i} {total} {linear} {spec[i]} {charts[i]}')
    for r in sorted(tally):
        t=tally[r]
        print(k,r,t['area']+t['twins']+t['cut'],t['area'],t['twins'],t['cut'],len(maps[r]),len(sysids[r]),t['leaves'],t['forced'],t['splits'])
        hit.update(sysids[r])
    print('Tables',k,len(old),'same ordinal',same,'symmetry used',list(states.values()).count('sym'),'all symmetry records',len(syms))
    assert len(old)=={7:4503,8:36266}[k]
assert not samples
print('Used bank entries',len(hit),'mat/uni/pos',*[sum(types[x]==t for x in hit) for t in ('mat','uni','pos')])
print('Visits',sum(usage.values()),'mat/uni/pos',usage['mat'],usage['uni'],usage['pos'])
assert len(hit)==16360
assert len(report)==198
if '--make' in sys.argv:(a/'expected.tmp').write_text('\n'.join(report)+'\n')
else:assert (a/'disks.log').read_text().splitlines()==report
print('PASS. All original and Lean ordinals agree by table code. 35 kernel literals linked.')
