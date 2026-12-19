"""Independent comparison of all packed inputs with the original lists.
The Lean theorems do not depend on this inventory or on its totals."""
import ast, lzma, re, sys
from collections import Counter
from pathlib import Path
d=Path(__file__).resolve().parent
a=d.parent/'algebra'
sys.path[:0]=[str(a),str(d.parent/'cover')]
from trace import parse, split
from propose import sourceBases,literal
previous=d.parent/'blocks'
if not __debug__:raise SystemExit('Run Python without -O')
def src(m):
    f=d/(m+'.lean')
    return (f if f.is_file() else previous/f.name).read_text()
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
for prefix in ['Pilot','Cluster','Wide','Hot']:
    idx=[]
    for f in sorted(d.glob(prefix+'[0-9]*.lean')):
        i=int(f.stem[len(prefix):])
        w,p,quick=literal(f)
        k=7 if prefix in ('Pilot','Cluster') else 8
        assert bank[i][0].startswith(str(k)+'_') and bank[i][1]=='mat' and bank[i][2]==w
        assert f'namespace Proposals.{"Seven" if k==7 else "Eight"}{i}' in f.read_text()
        assert w[2]==0 and (prefix=='Pilot' or quick)
        idx.append(i)
    if prefix=='Hot':popular=set(idx)
    if prefix=='Wide':wide=set(idx)
    extend(prefix,idx)
for k,prefix in [(5,'FiveSet'),(6,'SixSet')]:
    items=[i for f in sorted(d.glob(prefix+'[0-9]*.lean')) for i in validate(f,k)]
    extend(prefix,items)
    if k==5:five=set(items)
    else:six=set(items)
    print('Dimension',k,'cores',counts['bases',k],'maps',counts['maps',k],'row exchanges',counts['exchanges',k])
assert len(wide)==14 and len(five)==971 and len(popular)==77
alt=set(validate(d/"AlternateFive.lean",5))
assert alt==wide-{1763,9707}
print("Twelve second proofs, no extra keys.",len(alt))
seven=set(literal_keys('Residue7'))
assert new==seven|wide|popular|five|six
oldmask=mask('FullRecords')
old={i for i in range(len(bank)) if oldmask>>i&1}
assert not new&old and len(old)==8533
known=new|old
eight=wide|popular|five|six
after=set(literal_keys('Residue8'))-(wide|five)
assert sorted(after)==literal_keys('OpenEight')
assert sorted(after-(popular|six))==literal_keys('Remaining8')
for name,keys in [('ClosedRows',seven),('AddedRows',wide|five),('FrequentRows',popular),
    ('SixRows',six),('LateEight',popular|six),('EightRows',eight),
    ('BatchRows',new),('LatestRows',known)]:
    certified(name,keys)
print('Archive',len(known),'old',len(old),'new',len(new))
visits=Counter()
waiting=Counter()
sole=Counter()
gaps=Counter()
used=set()
for k in [7,8]:
    K=Counter()
    tables=full=part=oldfull=0
    with lzma.open(a/f'traces{k}.xz','rt') as inp:
        for line in inp:
            h,t=split(line)
            assert h[0]==k
            leaves,_=parse(t)
            if not leaves:continue
            K.update(leaves)
            if k==8:
                absent=set(leaves)-known
                gaps[len(absent)]+=1
                waiting.update(absent)
                if len(absent)==1:sole.update(absent)
            oldhits=sum(i in old for i in leaves)
            hits=sum(i in known for i in leaves)
            oldfull+=int(oldhits==len(leaves))
            tables+=1
            full+=int(hits==len(leaves))
            part+=int(0<hits<len(leaves))
    assert not set(K)&used
    assert set(K)==set(literal_keys('Known'+str(k)))|set(literal_keys('Residue'+str(k)))
    assert bitset(K)==int(re.search(r'^def requested : Nat := (0x[0-9a-f]+)$',src('Known'+str(k)),re.M)[1],16)
    assert set(K)-known==(set() if k==7 else set(literal_keys('Remaining8')))
    used.update(K);visits.update(K)
    print('Order',k,'keys',len(K),'covered',len(set(K)&known),'left',len(set(K)-known))
    print('Visits',sum(K.values()),'covered',sum(K[i] for i in known),'new',sum(K[i] for i in new))
    print('Tables',tables,'all',full,'previously',oldfull,'partial',part,'none',tables-full-part)
assert len(used)==16360 and known-used==set(literal_keys('ExtraRecords')) and len(known-used)==20
assert sum(visits.values())==41352 and sum(visits[i] for i in old)==20832
assert all(visits[i]==14 for i in popular)
for tag,sub in [('seven',seven),('five',five),('wide',wide),('hot',popular),('six',six)]:
    print('New visits',tag,sum(visits[i] for i in sub))
print('PASS',len(known&used),'of',len(used),'requested keys,',sum(visits[i] for i in known),'of',sum(visits.values()),'visits.')
print('The counts describe arithmetic availability. Matching the geometric traces is a separate proof.')

# Count a key once per table, even when several branches request it.
assert set(waiting)==set(literal_keys('Remaining8'))
assert sum(gaps.values())==35993 and gaps[0]==20622 and sum(sole.values())==gaps[1]
assert sum(waiting.values())==sum(size*tables for size,tables in gaps.items())
assert sum(visits[i] for i in waiting)==15656
rows=['archive_index,visits,distinct_tables,only_missing_here,variables,equations']
for i in sorted(waiting,key=lambda i:(-sole[i],-visits[i],i)):
    label,kind,w=bank[i]
    assert kind=='mat' and label.startswith('8_')
    assert 0<=sole[i]<=waiting[i]<=visits[i]
    rows.append(f'{i},{visits[i]},{waiting[i]},{sole[i]},{w[0]},{w[1]}')
assert gaps=={0:20622,1:15204,2:108,4:59}
assert all(bank[i][2][:2]==[7,7] for i in waiting)
assert Counter((visits[i],waiting[i],sole[i]) for i in waiting if visits[i]==14)=={(14,14,14):212,(14,14,0):2}
assert sum(sole[i] for i in waiting if visits[i]==14)==2968
report=('\n'.join(rows)+'\n').encode()
assert report==(d/'pending.csv').read_bytes()
print('Eight-tile tables by distinct missing keys',sorted(gaps.items()))
print('Remaining keys by number of visits',sorted(Counter(visits[i] for i in waiting).items()))
print('PASS',len(rows)-1,'pending indices ranked by tables with just that key missing.')
