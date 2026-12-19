"""Independent comparison of all packed inputs with the original lists.
The Lean theorems do not depend on this inventory or on its totals."""
import ast, lzma, re, sys
from collections import Counter
from pathlib import Path
d=Path(__file__).resolve().parent
a=d.parent/'algebra'
sys.path[:0]=[str(a),str(d.parent/'cover')]
from trace import parse, split
from motions import unpack
if not __debug__:raise SystemExit('Run Python without -O')
def src(m):return (d/(m+'.lean')).read_text()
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
bytype={s:[i for i,row in enumerate(bank) if row[1]==s] for s in ['pos','uni','mat']}
for i in bytype['pos']:
    mod=f'Case{i:05d}'
    code=read(src(mod).split('def record : Nat × List Int := ')[1].split('def hints')[0].strip())
    assert code==(i,bank[i][2]) and f'raw {mod}.record' in src('StrictEntries')
certified('StrictEntries',bytype['pos'])
certified('UnaryEntries',bytype['uni'])
print('Complete signed tapes',len(bytype['pos']),'Unary indices',len(bytype['uni']))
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
def items(m):
    text=src(m)
    if m.startswith('SquareSet'):
        for t in read(text.split('def data : List Square := ')[1].split('def targets')[0].strip()):
            (ix,n,R),u,c,g=t
            assert len(R)==1 and g in [168,192] and g%5 in (2,3)
            z=pull([u],[1]);z[-1]-=g
            assert z==[c*a for a in R[0]]
            yield 1,ix,n,R
        return
    ids,T,h,j,ops,factors=read(text.split('def base : Entry := ')[1].splitlines()[0])
    k=len(ids)
    assert h==[] and k==len(T) and k in [3,4,5] and sorted(ids)==list(range(k))
    for t in re.findall(r'^def batch\d+ : List Instance := (\[.*?\])\ntheorem',text,re.S|re.M):
        for (ix,n,R),change in read(t):
            assert len(change)==k and all(len(y) in (n,n+1) for y in change)
            # A linear map may omit its final zero constant, as in the Lean zipWith.
            change=[y+[0] if len(y)==n else y for y in change]
            L=[change[u] for u in ids]+[[0]*n+[1]]
            assert R==[pull(L,y) for y in T]
            if m=='Pattern3x000':worked.append(ix)
            yield k,ix,n,R
stats=Counter();templates=Counter();owner={};setmask={};inst=Counter()
done=set();flips=0; worked=[]
for file in sorted(d.glob('Ledger*.lean')):
    m=file.stem;text=file.read_text()
    mods=re.findall(r'^import ((?:SquareSet|Pattern)\w+)$',text,re.M)
    assert mods==re.findall(r'(\w+)\.targets',text)
    assert mods==re.findall(r'(\w+)\.verified',text)
    assert not done.intersection(mods)
    done.update(mods)
    frames=read(text.split('def frames : List (List Frame) := ')[1].split('def records')[0].strip())
    keys=[]
    for (k,ix,n,R),fs in zip((q for mod in mods for q in items(mod)),frames,strict=True):
        inst[k]+=1
        for i,v in zip(ix,fs,strict=True):
            tag,kind,data=bank[i]
            assert kind=='mat' and i not in owner and frame(n,R,v)==parse_entry(data)
            owner[i]=k
            stats[k,int(tag[0])]+=1
            keys.append(i);flips+=int(v[1]!=0)
    certified(m,keys)
    setmask[m]=keys
for m in done:
    if m.startswith('Pattern'):templates[int(m[7])]+=1
templates[1]=inst[1]
assert done=={f.stem for pat in ['Pattern*.lean','SquareSet*.lean'] for f in d.glob(pat)}
for m,t in [('SmallSystems','A'),('FiveSeven','B'),('FiveEight','C')]:
    ids=sum([x for j,x in setmask.items() if j.startswith('Ledger'+t)],[])
    certified(m,ids)
allkeys=set(bytype['pos']+bytype['uni']+list(owner))
certified('FullRecords',allkeys)
print('Checks of quadratic identities and variable orders')
for i in [1,3,4,5]:
    print('Dimension',i,'cores',templates[i],'substitutions',inst[i],'order 7',stats[i,7],'order 8',stats[i,8])
print('Reconstructed matrices',len(owner),'omitted rows exchanged',flips)
assert len(owner)==7506 and len(allkeys)==8533
assert len(worked)==33 and len(sum(worked,[]))==390
print('Worked example',len(worked),'maps,',len(sum(worked,[])),'archive entries')
def literal_keys(m):
    code=src(m)
    actual=sum([read(q) for q in re.findall(r'^def list\d+ : List Nat := (\[.*\])$',code,re.M)],[])
    assert mask(m)==bitset(actual)
    return actual
meta={};words=(d.parent/'linear/ordered8.txt').read_text().splitlines()
for l in (d/'positives.txt').read_text().splitlines():
    mod,k,r,i,j,c,g,q=l.split()
    head=(int(k),int(r),int(i),int(j),c,int(g))
    X=unpack(words[int(i)],c)
    tab='['+','.join('['+','.join('⟨%d,%d,%d,%d⟩'%z for z in row)+']' for row in X)+']'
    raw=((a if mod=='ChartProof05' else d)/(mod+'.lean')).read_text()
    assert raw.split('def item : Input := ')[1].splitlines()[0]==f'⟨{k},{r},{i},{j},'+tab+'⟩'
    assert head not in meta
    meta[head]=(int(q),read(raw.split('def data : Tape := ')[1].split(']')[0]+']'))
assert len(meta)==31
used=set();visits=total=0
for k in [7,8]:
    K=Counter();tables=hits=partial=0
    with lzma.open(a/f'traces{k}.xz','rt') as f:
        for l in f:
            head,u=split(l);leaves,c=parse(u)
            assert head[0]==k
            if not leaves:continue
            K.update(leaves)
            known=sum(i in allkeys for i in leaves)
            tables+=1;hits+=int(known==len(leaves));partial+=int(0<known<len(leaves))
            if any(bank[i][1]=='pos' for i in leaves):
                assert len(leaves)==1 and meta.pop(head)==(leaves[0],u)
    m=f'Residue{k}'
    left=sorted(set(K)-allkeys)
    assert literal_keys(m)==left and all(bank[i][1]=='mat' for i in left)
    good=f'Known{k}'
    assert literal_keys(good)==sorted(set(K)&allkeys)
    req=int(re.search(r'^def requested : Nat := (0x[0-9a-f]+)$',src(good),re.M)[1],16)
    assert req==bitset(list(K))
    assert not used.intersection(K)
    used.update(K)
    v=sum(w for i,w in K.items() if i in allkeys)
    visits+=v;total+=sum(K.values())
    print('Order',k,'used',len(K),'certified',len(set(K)&allkeys),'remaining',len(left))
    print('Leaf visits',sum(K.values()),'covered',v,'tables',tables,'all leaves covered',hits,'some',partial)
    print('Matrix records by dimension',*[sum(owner.get(i)==j for i in K) for j in [1,3,4,5]])
assert literal_keys('ExtraRecords')==sorted(allkeys-used)
print('All request lists match, with',len(allkeys-used),'unreferenced certified keys.')
assert not meta and len(used)==16360 and len(used&allkeys)==8513
assert len(used-allkeys)==7847 and (visits,total)==(20832,41352)
print('PASS',len(used&allkeys),'of',len(used),'referenced keys,',visits,'of',total,'leaf visits.')
print('Membership here concerns the arithmetic bank. A table also needs its geometric proof.')
