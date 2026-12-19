"""Rebuild every instruction word from its untrusted algebraic inputs.
The Lean proofs check arbitrary inputs. No regeneration result is imported by Lean."""
from pathlib import Path
import sys,ast
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent/'blocks'))
from rebuild import *
import re,rebuild
if not __debug__:raise SystemExit('Run without Python optimization')
def plan(w):
    P,H,steps,end=replay(w)
    F=[t[0] for t in steps]
    shifts={k:set() for k in range(-len(P),len(F))}
    keys={0}
    for t in steps+end:
        for k,r,c in t[-1]:
            shifts[k].add(r)
            keys.update(i+r for i in (P[~k] if k<0 else F[k]))
    for s in F:keys.update(s)
    for (s,d),a,g,h in end:
        keys.update(s);keys.update(i+j for i in s for j in H)
    x=next(iter(H))
    assert H=={x:1} and x in VAR
    def rank(v):
        a=((-v)>>(5*VAR.index(x)))%32
        return v-a*x,a
    columns={v:i for i,v in enumerate(sorted(keys,key=rank))}
    assert all(columns[i]+1==columns[i+x] for (s,d),a,g,h in end for i in s)
    labels=list(map(label,columns))
    assert len(set(labels))==len(labels)<1024
    mod=len(columns)
    while len(set(i%mod for i in labels))<len(columns):mod+=1
    table=sum(j<<(10*(i%mod)) for j,i in enumerate(labels))
    inverse=sum(i<<(30*j) for j,i in enumerate(labels))
    def lit(s):return slice_code((columns[i],s[i]) for i in sorted(s,key=columns.__getitem__,reverse=True))
    def mass(s):return sum(map(abs,s.values()))
    def combination(h):
        return slice_code((indices[k,r],c) for k,r,c in h),sum(mass(P[~k] if k<0 else F[k])*abs(c) for k,r,c in h)
    ids=[]
    def fan(k):
        nonlocal ids,indices
        q=sorted(shifts[k])
        ids=[(k,r) for r in q]+ids
        indices={i:j for j,i in enumerate(ids)}
        return listing(label(r) for r in q)
    indices={}
    seeds=[]
    for j in range(len(P)):
        if shifts[~j]:seeds.append(f'({j},{fan(~j)})')
    seeds=listing(reversed(seeds))
    ops=[];bound=0
    for k,(s,g,h) in enumerate(steps):
        enc,v=combination(h)
        bound=max(bound,mass(s)*abs(g)+v)
        ops.append(f'⟨{lit(s)},{g},{enc},{fan(k)}⟩')
    moves=[]
    prev,den={},1
    for c,((s,d),a,g,h) in zip(reversed(forms(w)[3]),end,strict=True):
        assert d*g==a*den
        enc,v=combination(h)
        bound=max(bound,abs(g)*mass(s)+abs(a)*(abs(c*den)+mass(prev)*mass(H))+v)
        moves.append(f'⟨{lit(s)},{d},{a},{g},{enc}⟩')
        prev,den=s,d
    layout=f'⟨{bound.bit_length()},{mod},{table},{inverse}⟩'
    def many(q):return '[\n   '+',\n   '.join(q)+']'
    return f'⟨{layout},\n  {seeds},\n  {many(ops)},\n  {many(reversed(moves))}⟩'


def encode(z):
    ids,rows,strict,v,cmd,factors=z
    return [len(ids),len(rows),len(strict),v,len(cmd),len(factors),*ids,
        *(t for r in rows for t in r),*strict,*(t for r in cmd for t in r),
        *(c for p,u in factors for c in [p,len(u),*u])]

def readLean(s):
    return ast.literal_eval(s.replace('⟨','(').replace('⟩',')'))

def literal(f):
    text=f.read_text()
    w=readLean(text.split('def record : List Int := ')[1].splitlines()[0])
    p=text.split('def instructions : Plan := ')[1].split('\ntheorem checked')[0].strip()
    return w,p,('L105.check' in text)

def sourceBases(text):
    for i in range(text.count(' : Entry := ')):
        z=readLean(text.split(f'def base{i} : Entry := ')[1].splitlines()[0])
        p=text.split(f'def hints{i} : Plan := ')[1].split(f'\ntheorem core{i}')[0].strip()
        yield i,z,p

def verify():
    n=slower=quick=0
    for prefix in ['Pilot','Cluster','Wide','Hot']:
        modules=sorted(d.glob(prefix+'[0-9]*.lean'))
        for f in modules:
            w,p,u=literal(f)
            assert p==(plan if u else rebuild.plan)(w),f.name
            slower+=int(not u)
            quick+=int(u)
        print('Exact reproduction',prefix,len(modules),flush=True)
    for prefix in ['FiveSet','SixSet','AlternateFive']:
        count=0
        for f in sorted(d.glob(prefix+'*.lean')):
            for j,z,p in sourceBases(f.read_text()):
                assert p==plan(encode(z)),(f.name,j)
                count+=1
        print('Exact reproduction',prefix,count,flush=True)
        n+=count
    print('Original evaluator',slower,'adjacent-column evaluator',quick+n,'total',slower+quick+n)
if __name__=='__main__':verify()
