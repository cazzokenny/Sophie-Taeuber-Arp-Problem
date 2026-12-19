"""Independent comparison of all packed inputs with the original lists.
The Lean theorems do not depend on this inventory or on its totals."""
import ast, lzma, re, sys
from collections import Counter
from pathlib import Path
d=Path(__file__).resolve().parent
a=d.parent/'algebra'
c=d.parent/'seven'
sys.path[:0]=[str(a),str(c),str(d.parent/'cover')]
from trace import parse, split
from motions import unpack
import csv,hashlib
from collections import defaultdict
from propose import sourceBases,literal
previous=d.parent/'blocks'
if not __debug__:raise SystemExit('Run Python without -O')
def src(m):
    f=d/(m+'.lean')
    return (f if f.is_file() else c/f.name if (c/f.name).is_file() else previous/f.name).read_text()
def read(s):return ast.literal_eval(s.replace('⟨','(').replace('⟩',')'))
def bitset(l):
    assert len(set(l))==len(l)
    return sum(1<<j for j in l)
def mask(m):
    return int(re.search(r'^def mask : Nat := (0x[0-9a-f]+)$',src(m),re.M)[1],16)
def certified(m,indices):
    r=re.search(r'^theorem verified : Certified records (\d+) (0x[0-9a-f]+|mask) :=',src(m),re.M)
    assert r and len(indices)==int(r[1])
    assert bitset(indices)==(mask(m) if r[2]=='mask' else int(r[2],16))
def parse_entry(w):
    m,k,r,j,s,b=w[:6]
    n=(m+1)*(m+2)//2
    z=m+6
    return w[6:z],[w[z+i*n:z+(i+1)*n] for i in range(k)],r,j
bank=[]
with lzma.open(a/'systems.xz','rt') as stream:
    for line in stream:
        tag,kind,w=line.split(' ',2)
        bank.append((tag,kind,list(map(int,w.split()))))
assert len(bank)==16597
def digits(z,b,n):
    assert z>=0 and z<1<<(b*n)
    return [(z>>(b*i))%2**b for i in range(n)]
def permute(r,w):
    v=[]
    for x,k in zip(reversed(r),reversed(digits(w,3,len(r))),strict=True):
        assert k<=len(v)
        v.insert(k,x)
    return v
def frame(n,rows,f):
    lab,prepare,order,left=f
    q=(n+1)*(n+2)//2
    r=rows+[[v-256 for v in digits(z,9,q)] for z in left]
    if prepare:
        r=permute(r,prepare-1)
        r[0]=[-sum(c) for c in zip(*r,strict=True)]
    return digits(lab,3,n),permute(r,order),0,n-1

def pull(L,q):
    # Expand in the source variables, without the Lean monomial ordering.
    n=len(L[0]);v=[[0]*n for i in range(n)]
    weights=iter(q)
    for i,g in enumerate(L):
        for h in L[i:]:
            w=next(weights)
            if not w:continue
            for j,c in enumerate(g):
                if c:
                    for k,b in enumerate(h):
                        if b:v[min(j,k)][max(j,k)]+=w*c*b
    assert not list(weights)
    return [c for j,t in enumerate(v) for c in t[j:]]
def literal_keys(m):
    code=src(m)
    actual=sum([read(q) for q in re.findall(r'^def list\d+ : List Nat := (\[.*\])$',code,re.M)],[])
    assert mask(m)==bitset(actual)
    return actual

def validate(f,k):
    text=f.read_text()
    frames=iter(read(text.split('def frames : List (List Frame) := ')[1].split('def records')[0].strip()))
    records=[]
    for j,z,p in sourceBases(text):
        ids,T,h,v,ops,factors=z
        assert h==[] and len(ids)==k==len(T) and sorted(ids)==list(range(k))
        counts['bases',k]+=1
        batch=read(text.split(f'def batch{j} : List Instance := ')[1].split('theorem')[0].strip())
        for (indices,n,R),change in batch:
            assert len(change)==k and all(len(y) in (n,n+1) for y in change)
            change=[y+[0] if len(y)==n else y for y in change]
            L=[change[u] for u in ids]+[[0]*n+[1]]
            assert R==[pull(L,y) for y in T]
            counts['maps',k]+=1
            matches=next(frames)
            for i,t in zip(indices,matches,strict=True):
                assert bank[i][0].startswith('8_') and bank[i][1]=='mat'
                assert frame(n,R,t)==parse_entry(bank[i][2]),(f.name,j,i)
                counts['exchanges',k]+=int(bool(t[1]))
                records.append(i)
    assert list(frames)==[]
    certified(f.stem,records)
    return records

counts=Counter()
new=set()
def extend(tag,indices):
    assert not set(indices)&new and len(set(indices))==len(indices)
    new.update(indices)
    print(tag,'distinct matrices',len(indices))
simple=[]
reduced=[]
for f in sorted(d.glob('*.lean')):
    body=f.read_text()
    if 'namespace Proposals.Eight' in body:
        i=int(re.search(r'namespace Proposals.Eight(\d+)',body)[1])
        w,p,quick=literal(f)
        assert quick and bank[i][0].startswith('8_') and bank[i][1]=='mat' and bank[i][2]==w
        assert w[2]==0
        simple.append(i)
    if 'def batch0 : List Instance' in body:
        reduced+=validate(f,6)
extend('Direct',simple)
extend('Pulled back',reduced)
print('Dimension 6 cores',counts['bases',6],'maps',counts['maps',6],'row exchanges',counts['exchanges',6])
original=set(literal_keys('Remaining8'))
assert len(original)==6126 and sorted(original-new)==literal_keys('StillEight')
assert new<=original
oldmask=mask('LatestRows')
old={i for i in range(len(bank)) if oldmask>>i&1}
assert not new&old and len(old)==10254
known=new|old
certified('NewEight',new)
certified('CombinedRows',known)
ranking={int(v['archive_index']):int(v['visits']) for v in csv.DictReader((c/'pending.csv').open())}
assert set(ranking)==original
frequent={i for i,n in ranking.items() if n==14}
assert frequent<=new and len(frequent)==214
assert set(literal_keys('MostUsed'))==frequent
# Compare actual Lean input literals, orientations, positions and traces.
words=(a.parent/'linear/ordered8.txt').read_text().splitlines()
matches={}
for row in (d/'matched.txt').read_text().splitlines():
    m,k,r,i,j,code,g,*tags=row.split()
    h=(int(k),int(r),int(i),int(j),code,int(g))
    assert h not in matches
    matches[h]=(m,list(map(int,tags)))
def compare(h,leaves,t):
    m,tags=matches[h]
    assert tags==leaves
    item=read(src(m).split('def item : Input := ')[1].splitlines()[0])
    assert item==(*h[:4],unpack(words[h[2]],h[4]))
    assert read(src(m).split('def data : Tape := ')[1].split('theorem uses')[0].strip())==t
    assert read(src(m).split('requests (.area data)=')[1].split(' :=')[0])==leaves
checked=set()
patterns=Counter()
print('Archive',len(known),'old',len(old),'new',len(new))
visits=Counter()
waiting=Counter()
sole=Counter()
gaps=Counter()
used=set()
for k in [7,8]:
    K=Counter()
    bits=Counter()
    byid=defaultdict(lambda:[0,0,0,0])
    temp=Counter()
    zero=[]
    tables=full=part=oldfull=0
    with lzma.open(a/f'traces{k}.xz','rt') as inp:
        for line in inp:
            h,t=split(line)
            assert h[0]==k
            leaves,_=parse(t)
            if not leaves:
                zero.append(h[:4])
                byid[h[2]][0]+=1
                byid[h[2]][1]+=1
                temp[h[2]]+=1
                continue
            K.update(leaves)
            for key in leaves:bits[h[2]]|=1<<key
            if k==8:
                if h in matches:
                    assert h not in checked
                    compare(h,leaves,t)
                    checked.add(h)
                if set(leaves)&frequent:
                    assert set(leaves)<=frequent
                    patterns[tuple(leaves)]+=1
                absent=set(leaves)-known
                gaps[len(absent)]+=1
                waiting.update(absent)
                if len(absent)==1:sole.update(absent)
            oldhits=sum(i in old for i in leaves)
            hits=sum(i in known for i in leaves)
            b=byid[h[2]]
            b[0]+=1
            b[1]+=int(hits==len(leaves))
            b[2]+=len(leaves)
            b[3]+=hits
            temp[h[2]]+=int(oldhits==len(leaves))
            oldfull+=int(oldhits==len(leaves))
            tables+=1
            full+=int(hits==len(leaves))
            part+=int(0<hits<len(leaves))
    assert not set(K)&used
    assert set(K)==set(literal_keys('Known'+str(k)))|set(literal_keys('Residue'+str(k)))
    assert bitset(K)==int(re.search(r'^def requested : Nat := (0x[0-9a-f]+)$',src('Known'+str(k)),re.M)[1],16)
    assert set(K)-known==(set() if k==7 else set(literal_keys('StillEight')))
    used.update(K);visits.update(K)
    print('Order',k,'keys',len(K),'covered',len(set(K)&known),'left',len(set(K)-known))
    print('Visits',sum(K.values()),'covered',sum(K[i] for i in known),'new',sum(K[i] for i in new))
    print('Tables',tables,'all',full,'previously',oldfull,'partial',part,'none',tables-full-part)
    assert len(zero)=={7:0,8:4}[k]
    print(k,'area tickets without lookups',len(zero),zero)
    diskrows=[list(map(int,t.split()[1:])) for t in (a/'disks.log').read_text().splitlines() if t.startswith(f'PASS {k} ')]
    assert set(byid)<={u[2] for u in diskrows} and len(diskrows)=={7:18,8:180}[k]
    totals=[]
    for n,r,i,num,linear,stored,area in diskrows:
        assert n==k and area==byid[i][0] and num==linear+stored+area
        totals.append(' '.join(map(str,['WINDOW',k,i,*byid[i]]))+'\n')
    digest=hashlib.sha256(''.join(totals).encode()).hexdigest()
    print(k,'independent windows',digest)
    print(k,'all area tickets including zero visits',tables+len(zero),'retained',full+len(zero))
    print(k,'representatives with full arithmetic coverage',sum(u==v for u,v,w,x in byid.values()),
        'previously',sum(temp[i]==byid[i][0] for i in byid),'no area ticket',sum(not u for u,v,w,x in byid.values()))
    if k==8:
        print('Representative 84',*byid[84],'previously covered',temp[84])
        region=read(src('RegionKeys').split('def rows : List Row := ')[1].split('def covered')[0].strip())
        assert region==[(r[2],bits[r[2]]) for r in diskrows]
        left=mask('StillEight')
        assert sum((m&left).bit_count() for _,m in region)==len(waiting)
        q=['disk,all_tables,area_tickets,incomplete_tickets,keys,missing_keys,visits,missing_visits']
        for _,_,i,n,*_ in diskrows:
            a0,b0,c0,d0=byid[i]
            q.append(f'{i},{n},{a0},{a0-b0},{bits[i].bit_count()},{(bits[i]&left).bit_count()},{c0},{c0-d0}')
        rec=('\n'.join(q)+'\n').encode()
        assert rec==(d/'regions.csv').read_bytes()
assert len(used)==16360 and known-used==set(literal_keys('ExtraRecords')) and len(known-used)==20
assert sum(visits.values())==41352 and sum(visits[i] for i in old)==25696
assert all(visits[i]==ranking[i] for i in original)
assert checked==set(matches) and len(checked)==len(list(d.glob('Matched[0-9]*.lean')))
assert patterns==Counter({(i,):14 for i in frequent-{10807,10808}})|Counter({(10807,10808):14})
print('Most used',len(frequent),'visits',sum(visits[i] for i in frequent),'tables',sum(patterns.values()))
print('Matched literal tables',len(checked),'visits',sum(len(q) for m,q in matches.values()))
for tag,sub in [('direct',simple),('six',reduced)]:
    print('New visits',tag,sum(visits[i] for i in sub))
print('PASS',len(known&used),'of',len(used),'requested keys,',sum(visits[i] for i in known),'of',sum(visits.values()),'visits.')
print('The counts describe arithmetic availability. Matching the geometric traces is a separate proof.')

# Count a key once per table, even when several branches request it.
assert set(waiting)==set(literal_keys('StillEight'))
assert sum(gaps.values())==35993 and gaps[0]>=20622+2982 and sum(sole.values())==gaps[1]
assert sum(waiting.values())==sum(size*tables for size,tables in gaps.items())
assert sum(visits[i] for i in waiting)+sum(visits[i] for i in new)==15656
rows=['archive_index,visits,distinct_tables,only_missing_here,variables,equations']
for i in sorted(waiting,key=lambda i:(-sole[i],-visits[i],i)):
    label,kind,w=bank[i]
    assert kind=='mat' and label.startswith('8_')
    assert 0<=sole[i]<=waiting[i]<=visits[i]
    rows.append(f'{i},{visits[i]},{waiting[i]},{sole[i]},{w[0]},{w[1]}')
assert all(k<=4 for k in gaps)
assert all(bank[i][2][:2]==[7,7] for i in waiting)
assert max(visits[i] for i in waiting)<=4
report=('\n'.join(rows)+'\n').encode()
assert report==(d/'pending.csv').read_bytes()
print('Eight-tile tables by distinct missing keys',sorted(gaps.items()))
print('Remaining keys by number of visits',sorted(Counter(visits[i] for i in waiting).items()))
print('PASS',len(rows)-1,'pending indices ranked by tables with just that key missing.')
