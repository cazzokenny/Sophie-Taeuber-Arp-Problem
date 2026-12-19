"""Regenerate the terminal junction orders. Check the Lean input against
the enumeration and independently intersect all pairs of supporting lines."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import ast, os, re, shutil, subprocess, tempfile
root = Path(__file__).resolve().parents[1]
src = root/'src'
old = root/'audit'/'original504'
assert __debug__

def rerun():
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        for f in old.iterdir():
            if f.is_file() and f.suffix in {'.hpp','.cpp','.py'}:
                shutil.copyfile(f,t/f.name)
        cpp = t/'enumerate.cpp'
        source = cpp.read_text()
        emit = 'string line=emit(s);'
        assert source.count(emit)==1
        cpp.write_text(source.replace(emit,'string line=emit(s)+"|"+d.line();'))
        def run(*args,**kw):
            return subprocess.run(args,cwd=t,check=True,**kw)
        run('python3','-B','disks.py','9')
        run(os.environ.get('CXX','g++'),'-std=c++17','-O3','-fopenmp','-ftrapv',
            'enumerate.cpp','-o','orders')
        with (t/'disk9.txt').open() as f:
            return run('./orders','9',stdin=f,stdout=subprocess.PIPE,text=True).stdout

def read_word(s):
    data = s.split()
    k,n = int(data[1]), int(data[3])
    assert k==9
    j=4
    out=[]
    for m in range(n):
        deg=int(data[j])
        tiles=list(map(int,data[j+1:j+1+deg]))
        angles=list(map(int,data[-n+m]))
        assert len(angles)==deg and all(0<=i<9 for i in tiles) and all(0<=d<6 for d in angles)
        out.append(list(zip(tiles,angles)))
        j+=deg+1
    assert j==len(data)-n
    return out

def darts(word):
    out=set()
    for cycle in word:
        for (a,d),(b,_) in zip(cycle,cycle[1:]+cycle[:1]):
            j=(d+2)%6
            out.add((a,b,j) if j<3 else (b,a,j-3))
    return out

def boxes(s):
    v=list(map(int,s.split()))
    assert len(v)==55
    out=[]
    for i in range(1,55,6):
        d,e,g,h,j,k=v[i:i+6]
        out.append((-e,j,-h,d,-g,k))
    return v[0],out

# Vertices in (x,z,y,-x,-z,-y) coordinates. The determinants are 0 or ±1.
def vertices(p):
    a,b,c,d,e,f=p
    lines=[(1,0,b),(1,1,f),(0,1,d),(-1,0,-a),(-1,-1,-e),(0,-1,-c)]
    out=set()
    for (A,B,C),(D,E,F) in combinations(lines,2):
        det=A*E-B*D
        if not det: continue
        x=(C*E-F*B)//det
        y=(A*F-C*D)//det
        if all(i*x+j*y<=k for i,j,k in lines):
            out.add((x,x+y,y,-x,-x-y,-y))
    assert len(out)>=3
    return out

def contacts(side,ps):
    vs=[vertices(p) for p in ps]
    seams=set()
    for i,V in enumerate(vs):
        for d in range(6):
            t=max(u[d] for u in V)
            assert t<=side
            edge=[u[(d+1)%6] for u in V if u[d]==t]
            if min(edge)==max(edge):continue
            if t==side:seams.add((i,-1,d,max(edge)-min(edge)))
            if d>=3:continue
            for j,W in enumerate(vs):
                if t!=min(u[d] for u in W):continue
                other=[u[d+1] for u in W if u[d]==t]
                gap=min(max(edge),max(other))-max(min(edge),min(other))
                if gap>0:seams.add((i,j,d,gap))
    return seams

def canonical(p):
    V=vertices(p)
    # Dihedral orbit, normalizing the translation after each symmetry.
    def shifted(d,e):
        X=[(v[d],v[e]) for v in V]
        a=min(x for x,y in X)
        b=min(y for x,y in X)
        return tuple(sorted((x-a,y-b) for x,y in X))
    return min(shifted(i,(i+j)%6) for i in range(6) for j in (-2,2))

def layout_orbit(ps):
    # A single isometry fixing the frame centre acts on all nine pieces.
    v=[vertices(p) for p in ps]
    def view(i,j):
        return tuple(sorted(tuple(sorted((p[i],p[j]) for p in vs)) for vs in v))
    return min(view(i,(i+k)%6) for i in range(6) for k in (-2,2))

def check(text):
    lines=[s.split('|') for s in text.splitlines()]
    assert len(lines)==42
    assert [s for s,_ in lines]==(old/'candidates.txt').read_text().splitlines()
    words=[]
    certs=[]
    for j in range(7):
        w=(src/'Plus'/f'ContactTrace{j}.lean').read_text()
        words.extend(ast.literal_eval(w.split(':= ',1)[1].split('\n\ntheorem')[0]))
        b=(src/'Plus'/f'ContactData{j}.lean').read_text()
        for line in b.splitlines():
            if not line.startswith('  ⟨⟨['):continue
            cert=[]
            for a,d,o,c in re.findall(r'⟨(\d+),(n?[xyz]),(none|some \d+),(\d+)⟩',line.split(']')[0]):
                cert.append((int(a),-1 if o=='none' else int(o[5:]),('x','z','y','nx','nz','ny').index(d),int(c)))
            assert len(cert)==len(set(cert))
            certs.append(set(cert))
    cand=(src/'Poly'/'Candidates.lean').read_text()
    lean=[[int(x) for x in re.findall(r'-?\d+',s.split(']')[0])] for s in cand.splitlines() if s.startswith('  ⟨')]
    assert len(words)==len(lean)==len(certs)==len(lines)
    sizes=Counter()
    survivors=Counter()
    rejected=0
    for i,(s,w) in enumerate(lines):
        D,ps=boxes(s)
        assert lean[i]==[D]+[x for p in ps for x in p]
        assert read_word(w)==words[i]
        seams=contacts(D,ps)
        assert seams==certs[i]
        target={(a,b,d) for a,b,d,k in seams if b>=0}
        assert target==darts(words[i])
        sizes[len(target)]+=1
        if len({canonical(p) for p in ps})<9:
            rejected+=1
        else:
            assert D==504
            survivors[layout_orbit(ps)]+=1
    book=(src/'Poly'/'Side.lean').read_text()
    kits=Counter()
    layouts=Counter()
    for batch in re.findall(r'def tSide\d+ : List Box := \[(.*?)\]',book,re.S):
        ps=[tuple(map(int,p.split(','))) for p in re.findall('⟨([^⟩]+)⟩',batch)]
        layouts[layout_orbit(ps)]+=1
        shapes=[canonical(p) for p in ps]
        assert len(shapes)==len(set(shapes))==9
        kits[tuple(sorted(shapes))]+=1
    assert sorted(kits.values())==[4,4,4]
    assert rejected==30 and len(layouts)==12 and layouts==survivors
    print('Vertex orbits: 30 repeated-shape exclusions and 12 distinct surviving layouts at 504.')
    print('42 junction orders and all weighted seams match. Internal contact counts:',sorted(sizes.items()))
    print('Dihedral vertex sets give three kits with four layouts each.')

if __name__=='__main__':
    check(rerun())
