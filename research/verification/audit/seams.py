"""Exact companion check for the two five-tile arguments, using only Python integers.

Parse the Lean inputs and verify the length and area identities by convolution.
The coverage pass never uses branch rules or the order of the generated trees.
It uses one bit per possible assignment and Boolean matrix multiplication
over those bit sets. The geometry and the passage from real roots to a
contradiction with lattice lengths are proved separately in Lean.
"""
from pathlib import Path
from itertools import permutations, product, zip_longest
from math import isqrt, prod
from ast import literal_eval
import json
import re
if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve().parent
src = here.parent / "src" / "Plus"
prices = json.loads((here / "seam_prices.json").read_text())
edges = [(a,b) for b in range(5) for a in range(b)]
labels = 'abcde'
def word(line):
    w = ['.']*10
    for i,j,a,b in re.findall(r'\(h(\d) : R (\d) (\w) (\w)\)',line):
        k = edges.index((labels.index(a),labels.index(b)))
        assert int(i)==k and w[k]=='.'
        w[k]=j
    return ''.join(w)
def trim(v):
    u=list(v)
    while u and u[-1]==0:u.pop()
    return u
def add(*args):
    return trim(map(sum,zip_longest(*args,fillvalue=0)))
def mul(a,b):
    out=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return trim(out)
def positive(v):
    return not v or v[0]>=sum(map(abs,v[1:]))
def pay(L,w,weights,side):
    charge=[[trim(z) for z in row] for row in L]
    assert set(weights)=={i for i,j in enumerate(w) if j!='.'}
    for k,v in weights.items():
        a,b=edges[k]
        d=int(w[k])
        assert positive(v)
        for i,j in [(a,d),(b,(d+3)%6)]:
            charge[i][j]=add(charge[i][j],mul([-1],v))
    assert all(positive(x) for r in charge for x in r)
    return add(*(mul([v],x) for row in charge for v,x in zip(side,row)))
def arithmetic(name,w,proof,k,side,data):
    rates,flat=data
    z={int(i):list(map(int,r.split())) for i,r in
        re.findall(r'have z(\d) := tangent g\.\w+ ([0-9 ]+) \(by',proof)}
    L=[z.get(i,flat.get(str(i),[0]*6))[:6] for i in range(5)]
    floors=[]
    for i,(a,b,c,d,e,f) in enumerate(L):
        assert min(L[i])>=0 and a+b==d+e and b+c==e+f
        # The diagonal truncations have lengths b and e.
        area=2*(b+c)*(a+b)-b*b-e*e
        assert area>=0
        root=isqrt(6*10**12*area//k)
        assert root==(z[i][-1] if i in z else 0)
        floors.append(root)
    bill=pay([[[x] for x in row] for row in L],w,
             dict(zip([i for i,d in enumerate(w) if d!='.'],[[u] for u in rates])),side)
    assert len(bill)==1
    delta=k*sum(floors)-10**6*bill[0]
    if name.startswith('wall'):
        assert delta>0
    else:
        assert delta==0 and min(floors)==max(floors)>0
        if k==10:
            assert L[0]==[20,0,6,20,0,6] and floors[0]==12000000
        else:
            p=re.search(r'apply g\.p(\w{5})\.distinct',proof).group(1)
            i,j=map(labels.index,p[:2])
            row=L[j]
            if 'congrFlip' in proof:row=row[3:]+row[:3]
            assert i!=j and row==L[i]
def algebra(proof,w,k,side):
    B=int(re.search(r'def B : Int := (\d+)',proof).group(1))
    a={key:literal_eval(v) for key,v in re.findall(r'def (P|Q\d|W\d) : Co := (\[.*?\])',proof)}
    p=a['P']
    m=int(re.search(r'Avoid P (\d+)',proof).group(1))
    assert p[0]*sum(p)<0 and B>0 and m>1
    # Test all projective directions, including a denominator divisible by m.
    for x,y in product(range(m),repeat=2):
        if x or y:
            assert sum(z*pow(x,i,m)*pow(y,len(p)-1-i,m) for i,z in enumerate(p))%m
    H=[literal_eval('['+row+']') for row in re.findall(r'def H\d : Six Co := ⟨(.*?)⟩',proof)]
    assert len(H)==5
    L=[]
    for i,h in enumerate(H):
        assert len(h)==6 and positive(add(*h,[-1]))
        c=[add(h[d-1],h[(d+1)%6],mul([-1],h[d])) for d in range(6)]
        L.append(c)
        area=add(*(mul(v,z) for v,z in zip(c,h)))
        assert add(mul([k],area),[-6*B*B])==mul(p,a['Q'+str(i)])
    terms,coeff=re.search(r'theorem affine : same (.*?) (\[.*?\])=true',proof).groups()
    I=list(map(int,re.findall(r'per H(\d)',terms)))
    poly=literal_eval(coeff)
    assert 1<=len(I)<=2 and len(poly)==2 and poly[1]>0
    assert add(*(add(*H[i]) for i in I))==poly
    assert pay(L,w,{int(t[1:]):v for t,v in a.items() if t.startswith('W')},side)==[30*B]
    return len(p)-1,m
def cover(k,patterns):
    axes=['012' if a==0 or b==4 else '012345' for a,b in edges]
    if k==10:axes[6:]=['01','015','015','015']
    n=prod(map(len,axes))
    mask=(1<<n)-1
    # For each order relation, record the assignments forcing it.
    rel=[[[0]*6 for _ in range(5)] for _ in range(5)]
    for t,(i,j) in enumerate(edges):
        size=prod(map(len,axes[t+1:]))
        step=size*len(axes[t])
        seq=(mask//((1<<step)-1))*((1<<size)-1)
        for u,d in enumerate(map(int,axes[t])):
            rel[i][j][d]=rel[j][i][(d+3)%6]=seq<<(u*size)
    for d in range(6):
        for h in range(5):
            for i in range(5):
                for j in range(5):
                    rel[i][j][d]|=rel[i][h][d]&rel[h][j][d]
    missing=mask
    for i in range(5):
        for d in range(6):missing&=~rel[i][i][d]
    cycles=n-missing.bit_count()
    for bits in range(1,31):
        for d in range(6):
            x=mask
            for i in range(5):
                for j in range(5):
                    if (bits>>i)&1 and not ((bits>>j)&1):x&=rel[i][j][d]
            missing&=~x
    cuts=n-cycles-missing.bit_count()
    flip=[3,4,5,0,1,2] if k==17 else [4,3,2,1,0,5]
    print('k',k,'assignments',n,'directed cycles',cycles,'then cuts',cuts)
    for kind in ('wall','rigid','algebraic'):
        before=missing.bit_count()
        for word in patterns[kind]:
            pairs=[(i,j,int(d)) for (i,j),d in zip(edges,word) if d!='.']
            for p in permutations(range(5)):
                for action in (range(6),flip):
                    x=missing
                    for i,j,d in pairs:
                        r=rel[p[i]][p[j]][action[d]]
                        if not r: x=0;break
                        x&=r
                        if not x:break
                    if x:missing^=x
        print(kind,len(patterns[kind]),'certificates, removing',before-missing.bit_count())
    assert not missing
    print('Uncovered assignments',missing.bit_count())
def check(key,k,side,counts):
    def concat(part):
        return '\n'.join(p.read_text() for p in sorted(src.glob('Step'+key+part+'*.lean')))
    patterns=dict(wall=[],rigid=[],algebraic=[])
    rates=prices[key].copy()
    inp=concat('Wall')+'\n'+concat('Equal')
    for x in re.split(r'(?=^theorem (?:wall|rigid)\d+ )',inp,flags=re.M)[1:]:
        tag=x.split()[1]
        w=word(x.splitlines()[0])
        arithmetic(tag,w,x,k,side,rates.pop(tag))
        patterns[tag.rstrip('0123456789')].append(w)
    assert not rates
    degrees=[];mods=[]
    for t in re.split(r'^namespace I\d+\n',concat('Proof'),flags=re.M)[1:]:
        w=word(re.search(r'^theorem exclude .*',t,re.M).group())
        degree,m=algebra(t,w,k,side)
        degrees.append(degree);mods.append(m)
        patterns['algebraic'].append(w)
    assert tuple(map(len,patterns.values()))==counts
    print(key,'maximum polynomial degree',max(degrees),'largest modulus',max(mods))
    cover(k,patterns)
check('Quint',17,[15,32,17,0,0,0],(434,29,201))
check('Pan',10,[20,20,10,0,0,0],(387,2,219))
