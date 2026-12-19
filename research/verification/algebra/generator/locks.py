from emit import *
import sympy as sp
def boxes(B,v,D):
    t=[]
    for b in B:
        x=list(map(int,b@np.array(v+[D],dtype=object)))
        y=[min(x[i],x[i-1]+x[(i+1)%6]) for i in range(6)]
        t.append((-y[1],y[4],-y[3],y[0],-y[2],y[5]))
    return t
def signature(t):
    a,b,c,d,e,f=t
    return b-a,d-c,e-a-c,f-a-c
def collision(t):
    for i,j in itertools.combinations(range(len(t)),2):
        X=t[i]
        for k in range(12):
            if k==6:
                a,b,c,d,e,f=t[i]
                X=(c,d,a,b,e,f)
            if signature(X)==signature(t[j]):return [i,j,k]
            a,b,c,d,e,f=X
            X=(-d,-c,e,f,a,b)
    raise ValueError(t)
def lock(k,r,j,h,items,rec):
    J,den,st,B,W,R,ar=model(graph(h),k)
    D,M=rec
    L=sp.Matrix([list((np.array(m)@b)*4) for m,b in zip(M,B)])
    for i in range(k):L[i,-1]-=3*D
    n=J.shape[2]-1
    assert L.rank()==n
    assert all(sum(L[:,i])==0 for i in range(n+1))
    v=[sp.Rational(x*D) for x in L.nullspace()[0][:-1]]
    assert all(t.q==1 for t in v)
    v=list(map(int,v))
    base=[]
    for i in range(n):
        for a in (1,-1):
            h0=sp.zeros(1,n+1)
            h0[i]=a*D;h0[-1]=-a*v[i]
            sol,params=L.T.gauss_jordan_solve(h0.T)
            sol=sol.subs({s:0 for s in params})
            sol=[sp.Rational(x-min(sol)) for x in sol]
            m=math.lcm(*(x.q for x in sol));co=[int(x*m) for x in sol]
            assert sp.Matrix([co])*L==m*h0
            base.append((m,co))
    for z in items:
        i,t,c,q,o=z
        rev=(o[0]+1)%6!=o[1]
        da=tuple((e+3*rev)%6 for e in o)
        word=words[i]
        rows=unpack(word,c)
        def tile(a,b):
            return next(e[0 if rev else 1] for e in rows[q[a]] if e[3]==o[b])
        labels=[tile(*w[0]) for w in W]
        out=plan(k,r,j,h,[['ex',1]],'cut',word,z)[:-4]
        assert len(out)==2+4*len(rows)+4*len(rows)**2
        Bs=[None]*k
        terms=[]
        for a,m in enumerate(M):
            A=[m[da.index(b)] for b in range(6)]
            b0=[0,0]
            for d in range(1,5):b0.append(A[d]+b0[-1]-b0[-2])
            assert [b0[t-1]+b0[(t+1)%6]-b0[t] for t in range(6)]==A
            Bs[labels[a]]=np.array([B[a,da.index(b)] for b in range(6)])
            terms.append([5,labels[a],*b0,3*D,4])
        pair=collision(boxes(Bs,v,D))
        out.extend([D,*pair])
        for e,(m,co) in enumerate(base):
            if not e%2:out.append(v[e//2])
            steps=[[a,*terms[y]] for y,a in enumerate(co) if a]
            out.extend([int(m),*vec([len(steps),*sum(steps,[])])])
        print(k,r,i,t,c,j,*out)
for r in (5,6):
    words=(data/'ordered8.txt').read_text().splitlines()
    for j,h,items,kind,rec in load(8,r):
        if kind=='equal':lock(8,r,j,h,items,rec)
