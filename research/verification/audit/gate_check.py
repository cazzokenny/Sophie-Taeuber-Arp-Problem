"""Independent exact checks of the geometric filters and height certificates.

Only the standard library and the preceding ring audit are used. The input
is the Lean source as shipped. No serialized solver state is read.
"""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path
from math import gcd
import csv
import io
import re
from ring_base import src, catalogue, coeffs, expression, variables, weights
from ring_resultant import rows, prep, project
from ring_roots import positive
from ring_check import solve, CANDIDATES

if not __debug__:
    raise RuntimeError('Run without -O')
ks = 10, 11, 13, 17
expected = {10:(64,8064,671,10), 11:(64,13440,1228,0),
            13:(65,32175,2864,1), 17:(64,116480,10107,23)}

def read(tag):
    return (src/(tag+'.lean')).read_text()

def literal(t):
    return literal_eval(t.replace('⟨','(').replace('⟩',')'))

def bits(t):
    return ''.join({'false':'0','true':'1'}[v] for v in t.split(','))

def cells(t):
    return [a+bits(b) for a,b in re.findall(r'\(([PT]\d),⟨([truefals,]+)⟩\)',t)]

def residual():
    early = read('Ring65Filter').split('def removed',1)[1].split('def remaining',1)[0]
    square = read('Ring65Triangles').split('def squareList',1)[1].split('\ntheorem ',1)[0]
    blocked = cells(early)
    assert 'if k=13 then [] else' in early and len(blocked)==7 and blocked[-1]=='T41110'
    assert len(cells(square))==13
    return {k:set(cells(square)+blocked[:6+(k!=13)]) for k in ks}

def check_filters(key, forms, lines):
    """Read the signed linear factors and check all 15 homogeneous coefficients."""
    t = read('Gate66Case'+key)
    parsed = re.findall(r'Nat.b(lt|le) \(dot (⟨[0-9,]+⟩) w\) \(dot (⟨[0-9,]+⟩) w\)',t)
    certs = re.findall(r'apply (strict|weak)Of \(g:=(\d+)\) \(y:=(.*)\)\n',t)
    assert len(parsed)==len(certs)>0, key
    def slacks(v):
        s,a,b,c,d = v
        u = c+(key[0]=='T')*(d-b)
        return [c-a,d-b,s+a,s-u,s+b,s-d,s+a+b,s-c-d]+[
            (-1 if b=='1' else 1)*f(dict(zip(variables,v))) for b,f in zip(key[2:],lines)]
    E = [tuple(int(i==j) for i in range(5)) for j in range(5)]
    all_slacks = list(zip(*map(slacks,E)))
    strict = {l for i,l in enumerate(all_slacks) if i<8 or key[i-6]=='1'}
    def lin(t):
        assert re.fullmatch(r'[0-9*sabcd+\-]+',t)
        f = expression(t)
        l = tuple(f(dict(zip(variables,e))) for e in E)
        assert l in all_slacks
        return l
    tests=[]
    for (op,neg,pos),(kind,scale,body) in zip(parsed,certs):
        assert (op=='lt')==(kind=='strict') and int(scale)>0
        u = tuple(y-x for x,y in zip(literal(neg),literal(pos)))
        assert len(u)==5
        target = tuple(int(scale)*sum(x*y for x,y in zip(u,col)) for col in zip(*forms))
        total = [0]*15
        positive_term=False
        for term in body.split(' + '):
            m = re.fullmatch(r'(\d+)\*\((.*)\)',term)
            n,prod = (int(m[1]),m[2]) if m else (1,term)
            h = re.fullmatch(r'\(([^()]+)\)\*\(([^()]+)\)',prod)
            assert n>0 and h,(key,term)
            l,r = lin(h[1]),lin(h[2])
            positive_term |= (l in strict and r in strict)
            def dot(a,v):return sum(x*y for x,y in zip(a,v))
            c = coeffs(lambda v:n*dot(l,v)*dot(r,v))
            total = [a+b for a,b in zip(total,c)]
        assert tuple(total)==target and (op=='le' or positive_term), (key,body)
        tests.append((u,int(op=='lt')))
    return tests

def specials(key):
    p = src/('Gate66Rare'+key+'.lean')
    result={}
    if not p.exists():return result
    t=p.read_text()
    for a,b,z,v,r,c in re.findall(
            r'private theorem escape\w+ : ¬gets (\d+) ([PT]\d) ⟨([a-z,]+)⟩ (⟨[0-9,]+⟩) := by\n'
            r'  apply exceptional \(r:=(\[.*?\])\) \(c:=(⟨.*?⟩)\) \(project',t):
        w=literal(v)
        assert int(a)==sum(w) and b+bits(z)==key and w not in result
        result[w]=literal(c),literal(r)
    assert len(result)==t.count('private theorem escape')>0
    return result

def records(key, k, tests):
    t = read('Gate66Run'+key)
    tag = key+'k'+str(k)
    rare = literal(re.search(r'def ex'+tag+r' : List Five := (\[.*\])',t)[1])
    chunks = re.findall(r'private def ws'+tag+r'b(\d+) : List Five :=\s*(\[.*?\])\n'
                        r'private def cert'+tag+r'b\1 : List Cert :=\s*(\[.*?\])\n\n',t,re.S)
    assert chunks
    entries=[]
    for j,(ix,w,c) in enumerate(chunks):
        a,b=literal(w),literal(c)
        assert int(ix)==j and len(a)==len(b)<=48
        entries.extend(zip(a,b))
    def allowed(w):
        return all(sum(i*j for i,j in zip(w,u))>=v for u,v in tests)
    expected_ws = sorted(filter(allowed,weights(k)),key=lambda w:tuple(reversed(list(accumulate(w))[:-1])))
    assert expected_ws==[w for w,c in entries],(key,k,len(expected_ws),len(entries))
    assert rare==[w for w,c in entries if c==(0,0,[])]
    return entries,len(chunks)

def multiply(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r

def value(c,x):
    v=0
    for a in reversed(c):v=x*v+a
    return v

def factors(cert,ratios,stats):
    shift,scalar,parts=cert
    assert shift>=0 and scalar and parts
    out=[scalar]
    hits=[]
    for A,cs,m,inv in parts:
        f=cs+[A]
        assert A and cs
        out=multiply(out,f)
        if m:
            assert m>1 and A*inv%m==1 and all(value(f,h)%m for h in range(m))
            stats['modular']+=1
            stats['max_modulus']=max(stats['max_modulus'],m)
        else:
            assert A>0 and len(cs)==1
            if 0 < -cs[0] < 2*A:hits.append((-cs[0],A))
            stats['linear']+=1
    assert hits==ratios and out[0] and out[-1]
    assert set(positive(out))=={Q(n,d) for n,d in ratios}
    return [0]*shift+out

def run():
    assert not CANDIDATES
    skip=residual()
    totals={k:Counter() for k in ks}
    checks=Counter()
    hits=[]
    catalogue_rows=[]
    for name,mask,forms,lines in catalogue():
        key=name+mask
        if all(key in skip[k] for k in ks):continue
        tests=check_filters(key,forms,lines)
        rare=specials(key)
        checks['filters']+=len(tests)
        checks['strict']+=sum(x[1] for x in tests)
        checks['patterns']+=1
        delta=int(key[0]=='T')
        for k in ks:
            if key in skip[k]:continue
            entries,batches=records(key,k,tests)
            checks['batches']+=batches
            local=Counter()
            local['patterns']=1
            local['raw']=sum(1 for _ in weights(k))
            local['kept']=len(entries)
            cache={}
            for w,cert in entries:
                i=w[0]
                if i not in cache:
                    calc,pl,_=prep(forms,delta,k,i)
                    degree={1:12,2:14 if pl[3] else 16,3:20}[pl[0]]
                    sample=[(h,rows(forms,delta,k,i,h)) for h in range(-10,11)]
                    cache[i]=(calc,pl,degree,sample)
                calc,pl,degree,sample=cache[i]
                ratios=[]
                if cert==(0,0,[]):
                    cert,ratios=rare.pop(w)
                    assert ratios
                    local['exceptional']+=1
                coeff=factors(cert,ratios,checks)
                assert len(coeff)<=degree+1
                # Check the actual signed content, every shift, and every
                # coefficient by 21-point polynomial identity testing over Z.
                # The degree is at most 20, so this comparison is exact.
                for h,rs in sample:
                    R=[q[:5]+(q[5]-24*k*h*h*j,) for q,j in zip(rs,w[1:4])]
                    assert value(coeff,h)==project(R,pl)[0],(key,w,h)
                # Also compare the normalized polynomial from the old audit.
                g=gcd(*coeff)
                assert calc(w[1:4])==[a//g for a in coeff[cert[0]:]]
                for num,den in ratios:
                    H=Q(num,den)
                    U=Q(3*i,k)/H-delta*H/2
                    before=len(CANDIDATES)
                    assert solve(name,mask,forms,lines,k,w,H,checks) is None
                    points=CANDIDATES[before:]
                    assert all(p[-2]==0 for p in points)
                    if name=='T3':assert U<=0
                    local['heights']+=1
                    hits.append([k,key,*w,H,U,len(points)])
            totals[k].update(local)
            catalogue_rows.append([key,k,len(tests),local['raw'],len(entries),
                                   batches,local['exceptional'],local['heights']])
        assert not rare
    assert checks['patterns']==65 and checks['filters']==529 and checks['batches']==480
    assert checks['rational']==3 and not checks['inside'] and len(hits)==39
    assert {r[1] for r in hits if r[-1]}=={'P11000','P11101','T21000'}
    # Match the exact old coordinates. T2 lies on a side and both P1
    # records exceed a strict diagonal bound.
    prior=Path(__file__).with_name('ring_candidates.csv')
    with prior.open() as inp:
        old = list(csv.reader(inp))[1:]
    assert len(old)==21
    for pt in CANDIDATES:
        assert old.count(list(map(str,pt)))==1
        a,b,c,d=pt[9:13]
        if pt[0]=='T2':assert a+b==-1
        elif pt[1]=='1000':assert c+d>1
        else:assert a+b< -1
    assert sum(x['exceptional'] for x in totals.values())==34
    for k in ks:
        a=totals[k]
        assert tuple(a[j] for j in ('patterns','raw','kept','exceptional'))==expected[k]
        print(k, *(str(j)+'='+str(a[j]) for j in ('patterns','raw','kept','exceptional','heights')))
    print('Filter identities',checks['filters'],'strict',checks['strict'],'batches',checks['batches'])
    print('Modular factors',checks['modular'],'maximum modulus',checks['max_modulus'],
          'linear factors',checks['linear'])
    print('14870 projected polynomials agree at 21 integer values each (312270 exact evaluations).')
    print('34 exceptional rows, 39 height incidences, 3 rational positions, 0 interior positions.')
    return [('gate_rows.csv',['cell','k','filters','raw','kept','batches','exceptional','heights'],catalogue_rows),
            ('gate_heights.csv',['k','cell','center','bottom','right','top','left','height','width','rational_positions'],sorted(hits))]

def csv_bytes(header,data):
    b=io.StringIO()
    csv.writer(b,lineterminator='\n').writerows([header]+data)
    return b.getvalue().encode('utf-8')

if __name__=='__main__':
    for file,header,data in run():
        assert Path(__file__).with_name(file).read_bytes()==csv_bytes(header,data),file
    print('Matched 257 sign/size rows and all 39 height records.')
