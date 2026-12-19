from gaps import *
import math
from pathlib import Path as P
from collections import Counter
def vt(x):return tuple(map(int,x))
def norm(d):return np.array(normal(d%6),dtype=np.int64)
def vec(z):return [len(z),*z]
special=json.load(open(u/'positive.json'))
keys={z.split()[0]:i for i,z in enumerate(open(home/'accepted.data'))}
def plan(k,r,j,h,rec,kind,word,z):
    i,t,code,q,o=z
    rev=(o[0]+1)%6!=o[1]
    da=tuple((e+3*rev)%6 for e in o)
    rows=unpack(word,code);v=len(rows);m=2*v
    G=graph(h)
    src={(x,b):(a,d,tot+y) for x,R in enumerate(rows) for tot in [sum(map(len,rows[:x]))] for y,(a,d,g,b) in enumerate(R)}
    def ray(a,b):return src[q[a],o[b]]
    def tile(a,b):return ray(a,b)[0 if rev else 1]
    def unit(a,d):
        w=np.zeros(m,dtype=np.int64);w[2*a:2*a+2]=norm(d);return w
    J,den,st,B,W,R,ar=model(G,k)
    J=J.astype(np.int64);B=B.astype(np.int64);st=st.astype(np.int64);assert den==1
    n=J.shape[2]-1
    labels=[tile(*w[0]) for w in W]
    assert sorted(labels)==list(range(k)) and sorted(labels[:r])==list(range(r))
    for w in W:assert len({tile(a,b) for a,b in w})==1
    links=[];rows0=[]
    for a,L in enumerate(G):
        for b,c in L.items():
            if c>a:
                links.append((ray(a,b)[2],ray(c,(b+3)%6)[2]))
                rows0.append(unit(q[a],o[b])-unit(q[c],o[b]))
    refs=[]
    for l in range(n):
        e=np.zeros(n+1,dtype=np.int64);e[l]=1
        a,b=next((a,b) for a in range(v) for b in [0,4] if np.array_equal(norm(b)@J[a],e))
        refs.append((q[a],da[b]))
    E=np.array([unit(a,b) for a,b in refs]+rows0)
    assert E.shape==(m,m)
    M=np.rint(np.linalg.inv(E)).astype(np.int64)
    assert np.array_equal(E@M,np.eye(m)) and np.max(np.abs(M))<100
    out=[n,len(links),*sum((list(p) for p in refs+links),[]),*map(int,M.flatten())]
    def number(a):
        if a>=6*v:return a+1
        return q[a//6]*6+da[a%6]+1
    def anchor(a,b):return [q[a],da[b]]
    def cut(w):
        extr=0;seq=[];count=0
        for tag,c in w:
            if tag=='ex':extr+=c;continue
            count+=1
            if type(tag)==int:
                N=number(tag)-1
                if N<6*v:seq.extend([c,0,N//6,N%6])
                else:seq.extend([c,1,*links[N-6*v]])
            elif tag[0]=='arc':
                id0=next(l for l,a in enumerate(ar) if list(a)==tag[1])
                seq.extend([c,3,labels[id0]])
            else:
                l,L,area=tag
                assert area>0
                A=[L[da.index(b)] for b in range(6)]
                b0=[0,0]
                for a in range(1,5):b0.append(A[a]+b0[-1]-b0[-2])
                assert [b0[a-1]+b0[(a+1)%6]-b0[a] for a in range(6)]==A
                seq.extend([c,5,labels[l],*b0,math.isqrt(6*area*10**12//k),10**6])
        return [extr,*vec([count,*seq])]
    if kind=='cut':return out+[3,*cut(rec)]
    assert kind=='sign'
    one=np.zeros(n+1,dtype=np.int64);one[-1]=1
    pool=[None]*(len(st)+1+r);pool[0]=one
    for l,a in enumerate(st):pool[number(l)]=a
    for l,a in enumerate(ar):pool[1+len(st)+labels[l]]=np.array(a,dtype=np.int64)
    def end(signs):
        name=f'{k}_{r}_{j}_'+''.join(str(int(s>0)) for s in signs)
        pos=number(special[name][0]) if name in special else 0
        pieces=[keys[name],pos,k-1]
        lines=[(norm(b)@J[a])*s for (a,b),s in zip(R,signs)][::-1]+pool
        fast={vt(v0):i for i,v0 in enumerate(lines)}
        def find(d):
            if not any(d):return [0,0]
            if vt(d) in fast:return [0,1,fast[vt(d)]]
            if vt(-d) in fast:return [1,1,fast[vt(-d)]]
            for a,p in enumerate(lines):
                e=vt(d-p)
                if e in fast:return [0,2,a,fast[e]]
            for a,p in enumerate(lines):
                for b,x in enumerate(lines):
                    e=vt(d-p-x)
                    if e in fast:return [0,3,a,b,fast[e]]
            raise ValueError((name,vt(d)))
        for f in range(k-1):
            pieces.append(labels[f])
            for b in range(6):
                y=da.index(b)
                pieces.extend(find(B[f,y-1]+B[f,(y+1)%6]-B[f,y]))
        return [0,*pieces]
    def branch(a,signs):
        if a==r:return end(signs)
        x,y=R[a];s,p=rec[a]
        if s==0:return [2,*anchor(x,y),*branch(a+1,signs+[-1]),*branch(a+1,signs+[1])]
        return [1,*anchor(x,(y+(3 if s<0 else 0))%6),*cut(p),*branch(a+1,signs+[s])]
    return out+branch(0,[])
def run(k,r):
    words=(data/f'ordered{k}.txt').read_text().splitlines()
    path=home/f'bridge{k}{r}'
    count=0
    with path.open('w') as f:
        for j,h,items,kind,rec in load(k,r):
            if kind=='equal':continue
            for z in items:
                a=plan(k,r,j,h,rec,kind,words[z[0]],z)
                print(k,r,*z[:3],j,*a,file=f)
                count+=1
    print(k,r,count,path.stat().st_size,flush=True)
if __name__=='__main__':
    for item in sys.argv[1:]:run(*map(int,item))
