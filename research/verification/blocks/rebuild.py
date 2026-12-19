"""Generate reduction hints. No arithmetic result is trusted by the Lean checker."""
from pathlib import Path
from math import gcd
import lzma,sys
def records():
    f=Path(__file__).resolve().parent.parent / 'algebra' / 'systems.xz'
    with lzma.open(f,'rt') as stream:
        for i,line in enumerate(stream):
            tag,kind,s=line.split(' ',2)
            yield i,tag,kind,list(map(int,s.split()))
def read(w):
    m,k,d,j,n,b,*z=w
    z=iter(z)
    lst=lambda r:[next(z) for _ in range(r)]
    ids=lst(m)
    r=[lst((m+1)*(m+2)//2) for _ in range(k)]
    a=lst(d)
    cmd=[tuple(lst(2)) for _ in range(n)]
    fac=[(next(z),lst(next(z))) for _ in range(b)]
    assert not list(z)
    return ids,r,a,j,cmd,fac
def product(F):
    u=[1]
    for p,f in F:
        t=[0]*(len(f)+len(u)-1)
        for j,c in enumerate(u):
            for i,b in enumerate(f):t[i+j]+=c*b
        u=t
    return u
# High order degree and a complemented digit order give degree reverse lex.
VAR=[(1<<40)-(1<<(5*i)) for i in range(7)]
def forms(w):
    ids,rr,a,j,cmd,F=read(w)
    col=[VAR[i] for i in ids]+[0]
    sq=[x+y for i,x in enumerate(col) for y in col[i:]]
    def p(t,q):return {i:c for i,c in zip(t,q) if c}
    return [p(sq,r) for r in rr],p(col,a) if a else {VAR[j]:1},cmd,product(F)
def add(r,s,t=0,c=1):
    for i,d in s.items():
        x=r.get(i+t,0)+d*c
        if x:r[i+t]=x
        else:r.pop(i+t,None)
def times(H,a):
    t={}
    for i,c in H.items():add(t,a,i,c)
    return t
def scale(a,b):return {i:c*b for i,c in a.items()}
def diff(i,j):
    u=(-i)%2**40; v=(-j)%2**40
    return sum(x*max(0,((u>>(5*k))%32)-((v>>(5*k))%32)) for k,x in enumerate(VAR))
def replay(w):
    P,H,cmd,U=forms(w)
    F=[]; L=[];memo={}
    mask=sum(16<<(5*i) for i in range(7))
    def divides(i,j):return ((mask+j-i)&mask)==mask
    def locate(i):
        if i not in memo:memo[i]=next((k for k in reversed(range(len(L))) if divides(i,L[k])),None)
        return memo[i]
    def normal(f,d=0,raw=False):
        a=1; h={}
        if not raw:
            for _ in range(32768):
                i=max((i for i in f if locate(i)!=None),default=None)
                if i is None:break
                k=locate(i)
                q=F[k]
                b=q[L[k]]; c=f[i]
                g=gcd(b,c);b//=g;c//=g
                if b!=1:f=scale(f,b);d*=b;h=scale(h,b);a*=b
                add(f,q,i-L[k],-c);assert i not in f
                h[k,i-L[k]]=h.get((k,i-L[k]),0)-c
                if len(h)%4==0:
                    g=gcd(a,*h.values())
                    if g>1:a//=g; h={i:c//g for i,c in h.items()}; f={i:c//g for i,c in f.items()};d//=g
            else:raise ValueError("reduction limit")
        g=gcd(d,*f.values())
        assert g>0
        return ({i:c//g for i,c in f.items()},d//g),(a,h,g)
    steps=[]
    for i,j in cmd:
        if i<0:t=P[j].copy();pre=[(~j,0,1)]
        else:
            x,y=L[i],L[j]
            pre=[(i,diff(y,x),F[j][y]),(j,diff(x,y),-F[i][x])]
            t={}
            for k,r,c in pre:add(t,F[k],r,c)
        (s,_),(a,h,g)=normal(t,raw=i==-2)
        for k,r,c in pre:h[k,r]=h.get((k,r),0)+a*c
        z=gcd(g,*h.values())
        F.append(s);L.append(max(s));memo.clear()
        steps.append((s,g//z,[(k,r,c//z) for (k,r),c in h.items() if c]))
    q=({},1)
    end=[]
    for c in reversed(U):
        t=times(H,q[0]);add(t,{0:c*q[1]})
        q,(a,h,g)=normal(t,q[1])
        end.append((q,a,g,[(k,r,c) for (k,r),c in h.items() if c]))
    assert not q[0]
    return P,H,steps,end

sys.set_int_max_str_digits(0)
def label(i):
    l=0
    for k,x in enumerate(VAR):
        for _ in range(((-i)>>(5*k))%32):
            i-=x
            l=8*l+k+1
    assert not i and l<2**30
    return l
def listing(a):
    return '['+','.join(map(str,a))+']'
def slice_code(items):
    pairs=list(items)
    s=max((abs(c).bit_length() for i,c in pairs),default=0)
    w=0
    for i,c in reversed(pairs):
        assert 0<=i<1024
        w=(w<<(s+11))+(abs(c)<<11)+((c<0)<<10)+i
    assert len(pairs)<=1024
    return f'({s},{w})'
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
    columns={v:i for i,v in enumerate(sorted(keys))}
    labels=list(map(label,columns))
    assert len(set(labels))==len(labels)<1024
    mod=len(columns)
    while len(set(i%mod for i in labels))<len(columns):mod+=1
    table=sum(j<<(10*(i%mod)) for j,i in enumerate(labels))
    inverse=sum(i<<(30*j) for j,i in enumerate(labels))
    def lit(s):return slice_code((columns[i],s[i]) for i in sorted(s))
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
def reproduce(f,w):
    expected=f.read_text().split("def hints : Plan := ")[1].split("\n\n")[0]
    if plan(w)!=expected:raise ValueError(f.name)
if __name__=="__main__":
    import ast
    d=Path(__file__).resolve().parent
    total=0
    for i,tag,k,w in records():
        if k=="pos":
            reproduce(d/f"Case{i:05d}.lean",w);total+=1
    for f in sorted(d.glob("Pattern*.lean")):
        code=f.read_text().split('def base : Entry := ⟨')[1].split('⟩')[0]
        ids,rs,s,j,steps,factors=ast.literal_eval("("+code+")")
        w=[len(ids),len(rs),len(s),j,len(steps),len(factors),*ids,*sum(rs,[]),*s]
        for u,v in steps:w.extend([u,v])
        for p,t in factors:w.extend([p,len(t),*t])
        reproduce(f,w);total+=1
    if total!=754:raise ValueError(total)
    print('PASS',total,'packed plans reconstructed from the written equations and instructions.')
