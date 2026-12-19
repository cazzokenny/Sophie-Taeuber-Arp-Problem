"""Study 18. Independent endpoint and valuation calculations, using
explicit prime powers instead of the compressed Lean induction."""
from fractions import Fraction as Q
from functools import cache
from math import factorial
from collections import Counter
from itertools import product
assert __debug__
def vp(n,p):
    assert n
    a=0
    while n%p==0:n//=p;a+=1
    return a
def val(x,p):
    if not x:return 10**6
    x=Q(x)
    return vp(x.numerator,p)-vp(x.denominator,p)
def scales(z,lo,hi,a):
    return lo+z*(hi-lo) if a else z
def copy(ts,lo,hi,a):
    return tuple(tuple(scales(v,lo,hi,j//2==a) for j,v in enumerate(b)) for b in ts)
@cache
def sliced(n):
    if n==1:return {((Q(0),Q(1),Q(0),Q(1)),)}
    return {tuple(sorted(copy(x,0,Q(i,n),a)+copy(y,Q(i,n),1,a)))
            for i in range(1,n) for x,y,a in product(sliced(i),sliced(n-i),[0,1])}
def axes(ts):
    for a in [0,2]:yield [(e[a],e[a+1]) for e in ts]
def flux(edges):
    d=Counter()
    for u,v in edges:
        d[v]+=1/(v-u);d[u]-=1/(v-u)
    return {x:t for x,t in d.items() if t}
def run(edges,p,a,lo,hi,fl):
    if hi<lo:return []
    ns=[];last=None
    for t in range(lo,hi+1):
        sel=[(x,y) for x,y in edges if min(val(x-a,p),val(y-a,p))>=t]
        n=len(sel);ns.append(n)
        if n!=last:first=t;last=n
        s=[x for x in fl if val(x-a,p)>=t]
        c=s[0] if len(s)==1 else a
        B=sum((x-c)*fl[x] for x in s)
        assert val(n-B,p)>=t-first+1
        if n==2 and len(s)<2:assert sel[0]==sel[1]
    return ns
def square(n,ts):
    pairs=[(b-a,d-c) for a,b,c,d in ts]
    assert all(w*h*n==1 for w,h in pairs)
    assert all((factorial(n)//(2 if len(set(pairs))==n else 1))%x.denominator==0 for t in ts for x in t)
    for edges in axes(ts):
        fl=flux(edges);assert fl=={0:-n,1:n}
        for x,y in edges:
            for p in [2,3,5,7]:
                H=val(y-x,p)
                assert H<=val(factorial(n-1),p)
                seq=run(edges,p,x,1,H,fl)
                if p==2 and H==val(factorial(n-1),p):
                    assert seq[-1]==2 and edges.count((x,y))>=2
for n in range(3,7):
    for T in sliced(n):square(n,T)
    print('18C',n,len(sliced(n)),'distinct sliced coordinate layouts checked')
def peel(n,m,parity):
    a=b=Q(1);ts=[]
    for j in range(n,m,-1):
        if j%2==parity:
            x=a*(j-1)/j;ts.append((x,a,Q(0),b));a=x
        else:
            y=b*(j-1)/j;ts.append((Q(0),a,y,b));b=y
    return a,b,ts
count=0
for n in range(3,31):
    for m in range(1,n-1):
        for s in [0,1]:
            u,v,T=peel(n,m,s)
            assert n*u*v==m
            for a,edges in zip((u,v),axes(T)):
                fl=flux(edges);assert fl=={0:m/a-n,1:n,a:-m/a}
                for p in [2,3,5,7,11,13,17,19,23,29]:
                    H=val(a,p)
                    assert -val(factorial(n)//factorial(m),p)<=H<=val(factorial(n-1)//factorial(m-1),p)
                    run(edges,p,0,1 if H>=0 else 1+H,H if H>=0 else 0,fl);count+=1
print('18D',count,'corner side/prime tests including negative exponents')
u,v,T=peel(139,3,1)
assert len(T)==136 and all(139*(b-a)*(d-c)==1 for a,b,c,d in T)
assert 139*u*v==3 and val(u,2)==134 and val(v,2)==-134 and val(v,137)==1
assert all(val(factorial(k-1)//2,2)<134 for k in range(4,139))
assert val(factorial(138)//2,2)==134
print('18B minimum 139. Project exponents',val(u,2),val(v,2),val(v,137))
x,y=axes(T)
J=[j for j in reversed(range(4,139,2)) for _ in range(vp(j,2))]
A=run(x,2,0,1,134,flux(x));B=run(y,2,0,-133,0,flux(y))[::-1]
assert A==[j-3 for j in J] and B==[139-j for j in J]
assert all(sum(val(r-l,2)>=t for l,r in x)==k for t,k in enumerate(A,1))
assert all(a+b==136 for a,b in zip(A,B))
assert Counter(Counter(val(r-l,2) for l,r in x[3:-1]).values())=={2:66}
print('18A construction only. 268 levels and 66 pairs after removing the four specified strips')
def legendre(n):
    a=0
    while n:
        n//=2;a+=n
    return a
for n in range(3,251):
    u,v,T=peel(n,1,1)
    T.append((Q(0),u,Q(0),v))
    spans=Counter((r-l,t-b) for l,r,b,t in T)
    assert spans[u,v]==2 and len(spans)==n-1 and max(spans.values())==2
    assert val(u,2)==legendre(n-1)
P=119989756886297
checks=0
for k in [254744,289779,716677,833152,1198076,1575863,1657303,1692338]:
    W,Y=Q(12*k,P),Q(1,4*k)
    delta=Q(24*k*k,P)
    assert 0<delta<1 and W==2*delta*Y and W*Y==Q(3,P)
    n=k-1
    assert 12*k<P and val(W,P)==-1 and val(Y,P)==0
    e=legendre(n-1)
    assert e==n-1-(n-1).bit_count()
    for m in range(1,n+1):
        ef=m-1-(m-1).bit_count()
        et=n-n.bit_count()-((m&-m).bit_length()-1)
        assert e>=ef and et>=ef and (m>2 or min(e,et)>0)
    checks+=n
print('18E',checks,'component sizes checked for both orientations. Independent strip recursion through 250.')
# The frame initials are taken from the input table in Section 7.
# Reconstruct physical polygons before normalizing either projection.
rows=[(254744,'y',Q(1229,2)),(289779,'x',8181),(716677,'y',2532),
      (833152,'x',31632),(1198076,'x',12864),(1575863,'y',25266),
      (1657303,'x',Q(1657303,81)),(1692338,'x',31452)]
def polygon(ps):
    pairs=list(zip(ps,ps[1:]+ps[:1]))
    edges=[(b-a,d-c) for (a,c),(b,d) in pairs]
    assert all(dx*dy*(dx+dy)==0 for dx,dy in edges)
    for (x,y),(r,s) in zip(edges,edges[1:]+edges[:1]):assert x*s-y*r>0
    return sum(x*v-y*u for (x,y),(u,v) in pairs)/2
a=Q(3,P)
U,V,R=peel(139,3,1)
for k,axis,z in rows:
    s=Q(12,P)*z;t=a/s-s/2;w=s+a/t;h=3*a/w
    u,v=(U,V) if axis=='x' else (V,U)
    X,Y=w/u,h/v
    assert 0<s<w<X and 0<t<t+s<h<Y and X*Y==139*a
    assert polygon([(0,0),(s,0),(s,t),(0,t+s)])==a
    assert polygon([(s,t),(w,t),(w,h),(0,h),(0,t+s)])==a
    assert (w-s)*t==a
    assert [val(l,P) for l in (Y,h,t,w,s)]==[0,0,-1,-1,-1]
    # Recreate the specimen with physical abscissas and ordinates.
    physical=[]
    for l,r,b,c in R:
        if axis=='y':l,r,b,c=b,c,l,r
        physical.append((l*X,r*X,b*Y,c*Y))
    T=[(s,w,Q(0),t)]+physical
    assert len(T)==137 and all((r-l)*(c-b)==a for l,r,b,c in T)
    x,y=axes(T)
    fl=flux(y)
    assert set(fl)=={0,h,t,Y} and fl[t]*t==1 and fl[Y]*Y==139 and fl[h]*h==-3
    assert run(y,P,0,0,0,fl)==[136]
    assert [i for i,(l,r) in enumerate(y) if min(val(l,P),val(r,P))<0]==[0]
    # Strip positions, including all endpoints and both possible axes.
    u1=Q(138,139);v1=Q(137,138);u2=u1*Q(136,137)
    assert [R[i] for i in (0,1,2,-1)]==[(u1,1,0,1),(0,u1,v1,1),(u2,u1,0,v1),(0,U,V,4*V/3)]
    boxcounts=Counter(val(r-l,2) for l,r,_,_ in R[3:-1])
    assert len(boxcounts)==66 and set(boxcounts.values())=={2}
    assert all(sum(n for f,n in boxcounts.items() if f>=i)==j-4-2*(i==1) for i,j in enumerate(J,1))
    print('18A',k,axis,'area, convexity, P projection, 5 positions, 132 residual widths pass')
# Thin-sector extension. Change units to one full width by one tile area.
# Selecting a different box cut cannot change the congruence of the count.
for k,axis,z in rows:
    s=Q(12,P)*z;t=a/s-s/2;w=s+a/t;h=3*a/w
    W0,Y0=Q(12*k,P),a/Q(12*k,P)
    assert Y0==Q(1,4*k) and W0*Y0==a
    S,U,V,D=s/W0,w/W0,h/Y0,t/Y0
    assert 0<S<U<1 and 0<D<D+s/Y0<V
    assert val(V,P)==0 and val(D,P)==-1 and (U-S)*D==1 and U*V==3
    for m in {1,k-3,137}:
        # Even if a trial size is geometrically impossible the signed
        # endpoint calculation is exact, with coincident terms combined.
        boundary=Counter()
        for y,l in [(m+2,1),(0,-1),(V,-U),(0,U),(D,U-S),(0,S-U)]:boundary[y]+=l
        assert sum(y*l for y,l in boundary.items())==m
        assert sum(y*l for y,l in boundary.items() if val(y,P)>=0)==m-1
        assert 0<=m-1<m<P
print("18 section 6. Eight rescales and 24 signed boundary sums including the smallest formal test.")
