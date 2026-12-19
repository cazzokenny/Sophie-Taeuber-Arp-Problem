"""Recompute the nine-piece ring and path certificates from the shipped source.

The ring calculation reuses the independent exact polynomial code in the
earlier ring audit. Paths use a small, separate sparse integer polynomial
implementation. No Lean evaluation, external solver or floating point.
"""
import ast
import re
from itertools import combinations, product
from collections import Counter
from math import prod
import gate_check as G

if not __debug__:
    raise RuntimeError('Please use Python without -O.')

def compositions(n):
    for cuts in combinations(range(1,9),n-1):
        ends=(0,*cuts,9)
        yield tuple(y-x for x,y in zip(ends,ends[1:]))

def ring():
    src=G.read
    choices=G.literal(src('Work69Orders').split('List Five :=',1)[1].split('theorem',1)[0].strip())
    assert choices==[w for w in reversed(list(compositions(5))) if max(w)==5]
    square=set(G.cells(src('Ring65Triangles').split('def squareList',1)[1].split('\ntheorem ',1)[0]))
    def source(name):
        alt=name.replace('Gate66Case','Work69Wall')
        return src(alt if (G.src/(alt+'.lean')).exists() else name)
    stats=Counter()
    seen=set()
    for name,mask,forms,lines in G.catalogue():
        key=name+mask
        assert key not in seen
        seen.add(key)
        if key in square:
            stats['square']+=5
            continue
        G.read=source
        try:
            tests=G.check_filters(key,forms,lines)
        finally:
            G.read=src
        t=src('Work69Sweep'+name)
        assert 'theorem clear'+key+' ' in t
        keep=[w for w in choices if all(sum(x*y for x,y in zip(w,u))>=v for u,v in tests)]
        stats['wall']+=5-len(keep)
        data=re.findall(r'private def data'+key+r' : List Cert :=\s*(\[.*?\])\n',t,re.S)
        assert len(data)==bool(keep)
        if not keep:
            continue
        packs=G.literal(data[0])
        assert len(packs)==len(keep)
        delta=int(name.startswith('T'))
        for w,packet in zip(keep,packs):
            coeff=G.factors(packet,[],stats)
            calc,plan,_=G.prep(forms,delta,9,w[0])
            assert len(coeff)<=21
            for h in range(-10,11):
                rows=G.rows(forms,delta,9,w[0],h)
                rows=[r[:5]+(r[5]-216*h*h*j,) for r,j in zip(rows,w[1:4])]
                assert G.value(coeff,h)==G.project(rows,plan)[0],(key,w,h)
            stats['projected']+=1
    assert len(seen)==81 and square<=seen
    assert (stats['square'],stats['wall'],stats['projected'])==(65,319,21)
    print('Ring   81 sign rows times 5 weights = 405. Square rows 65, sign exclusions 319, exact projections 21.')
    print('Ring   441 integer evaluations,',stats['modular'],'modular factors and',stats['linear'],'linear factors.')

class Poly(dict):
    """A key is a sorted word in the variable names. Zero has no keys."""
    @staticmethod
    def cast(a):
        if isinstance(a,Poly):
            return a
        assert type(a) is int
        return Poly({'':a} if a else {})
    def __add__(self,b):
        out=Poly(self)
        for k,t in Poly.cast(b).items():
            out[k]=out.get(k,0)+t
            if not out[k]:
                del out[k]
        return out
    __radd__=__add__
    def __mul__(self,b):
        out=Poly()
        for m,i in self.items():
            for n,j in Poly.cast(b).items():
                key=''.join(sorted(m+n))
                out[key]=out.get(key,0)+i*j
        return Poly({k:a for k,a in out.items() if a})
    __rmul__=__mul__
    def __neg__(self):
        return -1*self
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return (-self)+b
    def __pow__(self,n):
        assert 0<=n<=30
        return prod([self]*n,start=Poly.cast(1))

variables={x:Poly({x:1}) for x in 'huvabcd'}
def polynomial(text):
    def walk(n):
        if isinstance(n,ast.Constant):
            return Poly.cast(n.value)
        if isinstance(n,ast.Name):
            return variables[n.id]
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):
            return -walk(n.operand)
        assert isinstance(n,ast.BinOp)
        a=walk(n.left)
        if isinstance(n.op,ast.Pow):
            return a**n.right.value
        b=walk(n.right)
        if isinstance(n.op,ast.Add):
            return a+b
        if isinstance(n.op,ast.Sub):
            return a-b
        assert isinstance(n.op,ast.Mult)
        return a*b
    return walk(ast.parse(text.strip().replace('^','**'),mode='eval').body)

def areas(tag):
    h,u,v,a,b,c,d=variables.values()
    i,j,k=map(int,tag[1:])
    if tag[0]=='Y':
        return (2*u*(u+1-h)-i*(u-h)**2-j*(u-1)**2,
                2*v*(v+1-h)-k*(v-h)**2,
                2*h+h*h-u*u-v*v+i*(u-h)**2+k*(v-h)**2)
    return (2*(1+a)*(1+a+b)-i*a*a-j*(a+b)**2,
            2*(1-a)*(1+b)-(1-i)*a*a-(1-c)**2,
            2*(1+d)*(1-c)-k*d*d-(1+b)**2+(b+c)**2,
            2*(1-d)*(1-c-d)-(1-k)*d*d)

def cut(tag,forms,stats):
    t=G.read('Work69Cut'+tag)
    fields='center bottom right top'.split()
    def line(expr,w):
        out=0
        for x in expr.split('+'):
            k,*name=x.split('*w.')
            out+=int(k)*(w[fields.index(name[0])] if name else 1)
        return out
    tests=re.findall(r'Nat.blt \((.*?)\) \((.*?)\)',t)
    eq=re.findall(r'\(_?e\d : 3\*\((.*?)\)=2\*w\.(\w+)\)',t)
    assert [(polynomial(a),b) for a,b in eq]==list(zip(forms,fields))
    goals=[line(r,[3*f for f in forms])-line(l,[3*f for f in forms])+
           line(r,[0]*4)-line(l,[0]*4) for l,r in tests]
    if tag.startswith('Z'):
        goals.insert(0,18-3*sum(forms))
    pos=re.findall(r'have hp : 0<\((.*?) : Rat\) :=',t)
    assert len(pos)==len(goals)>0,(tag,len(goals),len(pos))
    strict={'1'}|set(re.findall(r'\(h\d+ : 0< (.*?)\)',t))
    weak=set(re.findall(r'\(h\d+ : 0≤ (.*?)\)',t))
    for target,proof in zip(goals,pos):
        val=polynomial(proof)
        assert val and target and val*next(iter(target.values()))==target*val[next(iter(target))]
        assert val[next(iter(target))]*target[next(iter(target))]>0
        good=False
        for x in proof.split(' + '):
            q=re.fullmatch(r'\((\d+)\*\(\(([^()]+)\)\*\(([^()]+)\)\)\)',x)
            assert q and int(q[1])>0 and {q[2],q[3]}<=strict|weak,(tag,x)
            good|={q[2],q[3]}<=strict
        assert good,tag
        stats['sign']+=1
    return [w for w in compositions(len(forms)+1) if all(line(l,w)<line(r,w) for l,r in tests)]

def eliminate(tag,w,forms,stats):
    suffix=tag+'s'+''.join(map(str,w))
    t=G.read('Work69Drop'+suffix)
    eq={n:polynomial(f) for n,f in re.findall(r'\((e\d) : (.*?)=0\)',t)}
    assert eq=={'e'+str(i):3*f-2*j for i,(f,j) in enumerate(zip(forms,w))}
    pattern=(r'have (g\d) : (.*?)=0 := by\n    apply combine (\w+) (\w+) (\d+)\n'
             r'      \((.*?)\)\n      \((.*?)\) \(by decide\)')
    comb=re.findall(pattern,t)
    assert len(comb)==len(forms)-1==t.count('apply combine')
    for key,r,a,b,n,x,y in comb:
        z=polynomial(r)
        assert int(n)>0 and int(n)*z==polynomial(x)*eq[a]+polynomial(y)*eq[b],(suffix,key)
        eq[key]=z
        stats['bezout']+=1
    pieces={key:ast.literal_eval(z) for key,z in re.findall(r'private def P(\d+) : Five.Co := (\[.*\])',t)}
    avoid=re.findall(r'private theorem avoid(\d+) : Five.Avoid P\1 (\d+)',t)
    assert set(pieces)=={k for k,_ in avoid}
    for key,mod in avoid:
        co=pieces[key]
        m=int(mod)
        assert m>1 and co[-1]
        for i,j in product(range(m),repeat=2):
            if i or j:
                assert sum(v*i**z*j**(len(co)-z-1) for z,v in enumerate(co))%m
                stats['pairs']+=1
        stats['factors']+=1
        stats['maxmod']=max(stats['maxmod'],m)
        stats['degree']=max(stats['degree'],len(co)-1)
    final=re.search(r'apply stop g2 (.*?) \((-?1)\) \(by decide\)',t)
    v=Poly.cast(int(final[2]))
    uses=re.findall(r'avoid(\d+) (\w)',final[1])
    for k,x in uses:
        v*=sum(q*variables[x]**j for j,q in enumerate(pieces[k]))
    if suffix=='Z001s22221':
        c=variables['c']
        assert '(hc : -1<c)' in t and pieces['9']==[1,-6,3]
        assert Poly({k:j for k,j in eq['e3'].items() if 'c' not in k})==2*polynomial('3*d^2-6*d+1')
        v*=c**4*(3*c+5)
    assert v==eq['g2'],suffix
    return suffix

def paths():
    stats=Counter()
    used=set()
    for family,raw,left in [('Y',224,20),('Z',560,42)]:
        masks=['000','100','110','101'] if family=='Y' else [format(x,'03b') for x in range(8)]
        total=kept=0
        for m in masks:
            tag=family+m
            forms=areas(tag)
            total+=len(list(compositions(len(forms)+1)))
            ws=cut(tag,forms,stats)
            kept+=len(ws)
            used.update(eliminate(tag,w,forms,stats) for w in ws)
        assert (total,kept)==(raw,left)
        print(f'{family}      {total} assignments, {total-kept} sign exclusions, {kept} exact eliminations.')
    assert used=={p.stem[10:] for p in G.src.glob('Work69Drop*.lean')}
    print('Paths ',stats['sign'],'strict sign identities,',stats['bezout'],'elimination identities and',len(used),'factorizations.')
    print('Paths ',stats['factors'],'factor tests,',stats['pairs'],'nonzero residue pairs, highest degree',stats['degree'],'and largest modulus',stats['maxmod'])
    print('Exceptional c=0 branch reduces to 3d^2-6d+1, tested modulo 7. The other linear root is below -1.')

if __name__=='__main__':
    ring()
    paths()
