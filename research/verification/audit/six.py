"""Independent terminal checks, with a separate exhaustive covering algorithm."""
import re,json,subprocess,tempfile,os
from collections import Counter
from ast import literal_eval
from math import gcd,isqrt
from fractions import Fraction
from pathlib import Path
from itertools import zip_longest
if not __debug__: raise RuntimeError('Assertions must be enabled')
here=Path(__file__).resolve().parent
src=here.parent/'src'/'Plus'
pairs=[(i,j) for j in range(6)for i in range(j)]
directions=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def pat(line):
    w=['.']*15
    for d,i,j in re.findall(r': R ([0-5]) ([a-f]) ([a-f])\)',line):
        k=pairs.index((ord(i)-97,ord(j)-97))
        assert w[k]=='.'
        w[k]=d
    return ''.join(w)
def unique(text,pattern):
    value,=re.findall(pattern,text)
    return value
def rows(text):
    out=[[0]*7 for _ in range(6)]
    for n,ordn,vals in re.findall(r'have t(\d) := tangent g\.(\w+) ([0-9 ]+) \(by',text):
        j=int(n)
        assert ordn=='first second third fourth fifth sixth'.split()[j]
        out[j]=list(map(int,vals.split()))
        assert len(out[j])==7
    return out
def area(lengths):
    x=y=A=0
    for l,(u,v) in zip(lengths,directions):
        assert l>=0
        A+=l*(x*v-y*u)
        x+=l*u
        y+=l*v
    assert x==y==0 and A>=0
    return A
def residual(w,weights,L):
    result=[r[:] for r in L]
    assert len(w)==len(weights)==15
    for d,(i,j),q in zip(w,pairs,weights):
        assert q>=0
        if not q:continue
        r=int(d)
        result[i][r]-=q
        result[j][(r+3)%6]-=q
    assert min(map(min,result))>=0
    return sum(map(sum,result))
geometry=[pat(l)for l in (src/'SixFork.lean').read_text().splitlines() if re.match(r'theorem (cut|tri)\d+ ',l)]
cases={int(n[3:])if n.startswith('res')else 397:pat(line)for n,line in re.findall(r'\| (res\d+|unk0) (.*)',(src/'SixBoard.lean').read_text())}
assert len(geometry)==6 and set(cases)==set(range(398))
walls={}
slacks=[]
sheets=json.loads((here/'six_walls.json').read_text())
for p in sorted(src.glob('SixWall*.lean')):
    for t in p.read_text().split('theorem ')[1:]:
        key=t.split()[0]
        w=pat(t.splitlines()[0])
        assert key not in walls
        walls[key]=w
        W,L=sheets[key]
        assert len(L)==6 and all(len(l)==6 for l in L)
        bound=0
        for l,g in zip(L,rows(t)):
            a=area(l)
            if not a:
                assert l[:3]==l[3:] and not any(g)
            else:
                assert l==g[:6] and g[6]==isqrt(a*10**12)
                bound+=g[6]
        slack=Fraction(bound,10**6)-residual(w,W,L)
        assert slack>0
        slacks.append(slack)
assert len(walls)==len(sheets)==436
print('Strict tangent contradictions',len(walls),'least normalized margin',min(slacks),flush=True)
def evaluate(cs,x):
    v=0
    for a in reversed(cs):v=v*x+a
    return v
def add(*args):
    return [sum(v)for v in zip_longest(*args,fillvalue=0)]
def neg(cs):return [-v for v in cs]
def floor(cs):return cs[0]-sum(map(abs,cs[1:])) if cs else 0
def unit(B,H,W,P,Q,w):
    assert B>0 and len(H)==6 and len(W)==15 and len(Q)==6
    assert all(floor(r)>=0 for r in W)
    rest=[[add(a[k-1],a[(k+1)%6],neg(a[k]))for k in range(6)]for a in H]
    for (i,j),d,c in zip(pairs,w,W):
        if not c:continue
        for t,k in ((i,int(d)),(j,(int(d)+3)%6)):
            rest[t][k]=add(rest[t][k],neg(c))
    assert all(floor(c)>=0 for r in rest for c in r)
    assert not any(add([-6*B],*(c for r in rest for c in r)))
    for a,q in zip(H,Q):
        assert len(a)==6 and floor(add(*a))>=1
        degree=max(0,2*(max(map(len,a))-1),len(P)+len(q)-2)
        # The two-cut formula is quadratic. Degree + 1 exact evaluations suffice.
        for x in range(-(degree//2),degree-degree//2+1):
            b,f,d,na,ne,nc=(evaluate(v,x)for v in a)
            A=2*(b+na)*(d+nc)-(na+nc-ne)**2-(b+d-f)**2
            assert A-B*B==evaluate(P,x)*evaluate(q,x)
            counts['samples']+=1
        counts['identities']+=1
counts=Counter()
degrees=Counter()
obstructions=set()
for p in sorted(src.glob('SixProof*.lean')):
    for n,t in re.findall(r'namespace Case(\d+)\n(.*?)end Case\1\n',p.read_text(),re.S):
        i=int(n)
        w=pat(unique(t,r'theorem exclude (.*)'))
        assert i not in obstructions
        # One retained board premise is deliberately stronger than required.
        assert all(d=='.' or d==v for d,v in zip(w,cases[i])),(i,w,cases[i])
        if w!=cases[i]:assert i==397
        obstructions.add(i)
        B=int(unique(t,r'def B : Int := (\d+)'))
        H=[literal_eval('['+unique(t,rf'def H{j} : Six Co := ⟨(.*)⟩')+']')for j in range(6)]
        co={k:literal_eval(v)for k,v in re.findall(r'def ([PQW]\d*) : Co := (.*)',t)}
        P=co['P']
        Q=[co['Q'+str(j)]for j in range(6)]
        W=[co.get('W'+str(j),[])for j in range(15)]
        assert P[-1] and evaluate(P,0)*evaluate(P,1)<0
        m=int(unique(t,r'Avoid P (\d+)'))
        assert m>1 and all(gcd(k,m)==1 for k in range(1,m))
        assert P[-1]%m and all(evaluate(P,k)%m for k in range(m))
        expr,a,b=unique(t,r'theorem affine : same (.*?) \[(-?\d+),(-?\d+)\]')
        ids=list(map(int,re.findall(r'per H(\d)',expr)))
        assert len(ids)==len(set(ids)) and int(b)>0
        assert not any(add(*[c for j in ids for c in H[j]],[-int(a),-int(b)]))
        counts[len(ids)]+=1
        unit(B,H,W,P,Q,w)
        degrees[len(P)-1]+=1
print('Projective obstructions',len(obstructions),'by degree',dict(sorted(degrees.items())))
print('Number of selected perimeters',[(j,counts[j]) for j in (1,2,3)])
print('Quadratic identities',counts['identities'],'evaluations',counts['samples'])
rational=json.loads((here/'six_rational.json').read_text())
proved=set()
for p in sorted(src.glob('SixEqual*.lean')):
    for n,t in re.findall(r'namespace Case(\d+)\n(.*?)end Case\1\n',p.read_text(),re.S):
        i=int(n)
        w=pat(unique(t,r'theorem exclude (.*)'))
        assert i not in proved and w==cases[i]
        proved.add(i)
        D,H=rational[str(i)]
        assert D>0 and len(H)==6
        L=[[h[d-1]+h[(d+1)%6]-h[d]for d in range(6)]for h in H]
        assert all(area(l)==D*D for l in L)
        assert rows(t)==[l+[D*10**6] for l in L]
        # Recompute the positive shared lengths by interval intersection.
        W=[]
        for z,(j,k) in zip(w,pairs):
            a,b=H[j],H[k]
            if z=='.':W.append(0);continue
            d=int(z)
            assert a[d]+b[(d+3)%6]<=0
            if a[d]+b[(d+3)%6]<0:W.append(0);continue
            lo=max(a[d]-a[d-1],-b[(d+4)%6])
            hi=min(a[(d+1)%6],a[d]+b[(d+2)%6])
            W.append(max(hi-lo,0))
        assert residual(w,W,L)==6*D
        u,v=map(lambda a:ord(a)-97,unique(t,r'apply g\.p(\w)(\w)\w{4}\.distinct'))
        assert u!=v
        assert any(all(L[u][d]==L[v][(r+d*sign)%6]for d in range(6)) for sign in (1,-1)for r in range(6))
assert len(obstructions)==382 and len(proved)==len(rational)==16
assert obstructions.isdisjoint(proved) and proved|obstructions==set(cases)
print('Rational equality cases',len(proved),'with a dihedrally congruent pair',flush=True)
with tempfile.TemporaryDirectory() as folder:
    exe=Path(folder)/'cover'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(here/'six_cover.cpp'),'-o',str(exe)],check=True)
    words=geometry+list(walls.values())+list(cases.values())
    assert len(words)==840
    subprocess.run([str(exe)],input='\n'.join(words)+'\n',text=True,check=True)
