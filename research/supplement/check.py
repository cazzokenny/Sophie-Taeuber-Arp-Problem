"""Independent comparison of all packed inputs with the original lists.
The Lean theorems do not depend on this inventory or on its totals."""
import ast, lzma, re, sys
from collections import Counter
from pathlib import Path
d=Path(__file__).resolve().parent
a=d.parent/'verification/algebra'
c=d.parent/'verification/seven'
sys.path[:0]=[str(a),str(c),str(d.parent/'verification/cover')]
from trace import parse, split
from motions import unpack
import csv,hashlib
from collections import defaultdict
from propose import sourceBases,plan,encode
previous=d.parent/'verification/blocks'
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
        assert plan(encode(z))==p,(f.name,j)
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
v=d.parent/'verification'
order=(d/'modules.txt').read_text().splitlines()
log=(d/'proof.log').read_text()
builds=list(csv.DictReader((d/'builds.csv').open()))
assert len(order)==len(set(order))==425
assert {p.stem for p in d.glob('*.lean')}==set(order)
assert not re.search('sorryAx|leanTrustCompiler|native_decide|error:|warning:',log)
assert [r['module'] for r in builds]==order
assert re.findall(r'^replaying (\S+)$',log,re.M)==order
def sha(b):return hashlib.sha256(b).hexdigest()
added={}
seen=set()
pos=0
for r in builds:
    m=r['module']
    f=d/(m+'.lean')
    assert sha(f.read_bytes())==r['source_sha256']
    text=f.read_text()
    assert not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',text)
    assert set(re.findall(r'^import (\w+)',text,re.M)).intersection(order)<=seen
    seen.add(m)
    mark='replaying '+m+'\n'
    q=log.index(mark,pos)
    assert sha(log[pos:q].encode())==r['compile_log_sha256']
    assert sha(mark.encode())==r['replay_log_sha256']
    pos=q+len(mark)
    if 'def batch0 : List Instance' in text:
        k=7 if m.startswith(('Intact','Steep')) else 6
        results=validate(f,k)
        for i in results:
            assert i not in added
            added[i]=m
assert pos==len(log)
assert len(added)==679 and len(set(added.values()))==395
with (v/'eight/pending.csv').open() as h:
    orig={int(r['archive_index']) for r in csv.DictReader(h)}
assert len(orig)==4375 and set(added)<=orig
byregion={int(i):int(h,16) for i,h in re.findall(r'^  \((\d+),(0x[0-9a-f]+)\)',(v/'eight/RegionKeys.lean').read_text(),re.M)}
assert len(byregion)==180
todo=orig-set(added)
assert len(todo)==3696
assert sum(bool(h&bitset(todo)) for h in byregion.values())==34
assert (d/'proved.csv').read_text()=='archive_index,module\n'+''.join(f'{i},{added[i]}\n' for i in sorted(added))
assert (d/'remaining.txt').read_text()==''.join(f'{i}\n' for i in sorted(todo))
print('Checked 425 module sources, archived build records and replay transcripts.')
print('Reconstructed',counts['bases',6],'six-variable and',counts['bases',7],'seven-variable certificates.')
print('Disjoint from the previous bank. New archive indices',len(added))
print('Eight-piece arithmetic',15056-len(todo),'of 15056. Uncovered',len(todo),'across 34 representatives.')
print('These inventory checks are separate from kernel replay and from proof of geometric coverage.')
