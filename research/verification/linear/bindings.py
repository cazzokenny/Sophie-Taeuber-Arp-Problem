"""Build explicit, independently checkable matches for the retained tables.
Usage: python3 bindings.py ordered9.txt left9.txt output-directory
The two numeric keys in each row are zero-based provenance labels only.
"""
from pathlib import Path
import ast,sys
from collections import Counter
home=Path(__file__).resolve().parent
def require(t,s):
    if not t:raise ValueError(s)

def read(t,code):
    k,r,*ws=t.split()
    require(k=='9' and len(code)==2*sum(map(len,ws)),'input size')
    rows=[]
    for word in ws:
        n=len(word)
        vals=list(map(int,word))
        g=list(map(int,code[:n]));ds=list(map(int,code[n:2*n]))
        code=code[2*n:]
        require(sum(g)==6 and all(0<e<=3 for e in g) and all(0<=v<6 for v in ds),'angles')
        require(all((ds[i]-ds[i-1])%6==g[i] for i in range(n)),'cyclic gaps')
        rows.append(list(zip(vals,vals[1:]+vals[:1],g,ds)))
    return rows[::-1]

def traces():
    out=[]
    for i in range(7):
        text=(home.parent/'src'/'Plus'/f'ContactTrace{i}.lean').read_text()
        out.extend(ast.literal_eval(text.split(':= ',1)[1].split('\n\ntheorem')[0]))
    require(len(out)==42,'record count')
    for w in out:
        yield [(a,b,d) for row in w for (a,d),(b,_) in zip(row,row[1:]+row[:1])]

def graph(t,sym):
    # The normal index of a ray d is (d+2) mod 6 in x,z,y,-x,-z,-y order.
    G=[{} for i in range(9)]
    for a,b,d in t:
        v=(d+2-sym)%6
        if sym>=6:v=(2-v)%6
        for x,y,z in [(a,b,v),(b,a,(v+3)%6)]:
            require(G[x].setdefault(y,z)==z,'two different normals per contact')
    return G

def keys(G):return [tuple(sorted(row.values())) for row in G]

def perm(G,H):
    a,b=keys(G),keys(H)
    if sorted(a)!=sorted(b):return None
    p=[None]*9
    candidates=[[j for j in range(9) if a[i]==b[j]] for i in range(9)]
    order=sorted(range(9),key=lambda i:(len(candidates[i]),-len(G[i])))
    def search(t):
        if t==9:return p.copy()
        i=order[t]
        for j in candidates[i]:
            if j in p:continue
            if not all(G[i].get(l)==H[j].get(p[l]) for l in order[:t]):continue
            p[i]=j
            h=search(t+1)
            if h:return h
            p[i]=None
    return search(0)

def fields(rows):
    return '['+','.join('['+','.join('⟨%d,%d,%d,%d⟩'%pt for pt in row)+']' for row in rows)+']'

def run(path,left,dest):
    data=Path(path).read_text().splitlines()
    targets=[(i,j,graph(w,j)) for i,w in enumerate(traces()) for j in range(12)]
    out=[];hits=Counter();extra=[];witnesses=[]
    for x in Path(left).read_text().splitlines():
        d,b,code=x.split();rows=read(data[int(d)],code)
        H=graph([(a,y,z) for row in rows for a,y,_,z in row],0)
        matches=[(i,j,p) for i,j,G in targets if (p:=perm(G,H))]
        if not matches:
            extra.append(x);continue
        require(len({i for i,j,p in matches})==1,'ambiguous terminal record')
        i,j,p=matches[0]
        hits[i]+=1
        out.append(f'⟨{d},{b},{i},{p},{j},{fields(rows)}⟩')
        witnesses.append(' '.join(map(str,[d,b,i,j,*p])))
    dest=Path(dest)
    print('matches',len(out),'record indices',len(hits),'multiplicities',sorted(Counter(hits.values()).items()),'unmatched',len(extra))
    if extra:
        (dest/'unmatched.txt').write_text('\n'.join(extra)+'\n')
    (dest/'transports.txt').write_text('\n'.join(witnesses)+'\n')
    (dest/'data81.txt').write_text('\n'.join(out)+'\n')
    return len(extra)

if __name__=='__main__':sys.exit(int(run(*sys.argv[1:])>0))
