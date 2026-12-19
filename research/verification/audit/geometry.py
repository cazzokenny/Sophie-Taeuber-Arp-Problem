"""Independent exact polygon reader and generator. No Lean evaluator or project Python imports.
Template widths from platers and contributors, see src/LICENSE-Mondrian.txt."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import re
assert __debug__, 'Do not use -O'
SRC=Path(__file__).resolve().parents[1]/'src'/'Poly'
seed=[768,1280,14080,1408,12672,1584,11088,1848,7700,1540,5775,1925,
      4200,1575,1920,6720,1680,3465,2688,1792,2240,5040,5376,8960]
def template():
    # Maintain the skyline and insert the next rectangle at its lowest left corner.
    skyline=[0]*16128
    for w in seed:
        y=min(skyline);x=skyline.index(y);h=Q(16128*672,w)
        assert x+w<=16128 and skyline[x:x+w]==[y]*w
        skyline[x:x+w]=[y+h]*w
        yield tuple(Q(a,16128) for a in (x,x+w,y,y+h))
    assert skyline==[16128]*16128
rects=list(template())
def hull(points):
    def half(ps):
        s=[]
        for p in ps:
            while len(s)>1:
                x,y=s[-2];u,v=s[-1]
                if (u-x)*(p[1]-y)>(v-y)*(p[0]-x):break
                s.pop()
            s.append(p)
        return s[:-1]
    p=sorted(set(points))
    return half(p)+half(p[::-1])
def poly(a,b,c,d,e,f):
    pts=[(x,y) for x in (a,b) for y in (c,d) if e<=x+y<=f]
    pts.extend((x,z-x) for x in (a,b) for z in (e,f) if c<=z-x<=d)
    pts.extend((z-y,y) for y in (c,d) for z in (e,f) if a<=z-y<=b)
    p=hull(pts)
    assert (a,b,c,d,e,f)==tuple(v for G in zip(*[(x,y,x+y) for x,y in p]) for v in (min(G),max(G)))
    return p
def read(module,name):
    s=(SRC/(module+'.lean')).read_text().split('def t'+name+' : List Box := [',1)[1].split(']',1)[0]
    return [poly(*map(int,z.split(','))) for z in re.findall('⟨([-0-9,]+)⟩',s)]
def grid(ps):
    d=lcm(*(x.denominator for p in ps for xy in p for x in xy))
    return [[(int(d*x),int(d*y)) for x,y in p] for p in ps],d
def area(p):
    return sum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1]))
def add(c,p,sign):
    for (x,y),(u,v) in zip(p,p[1:]+p[:1]):
        if x==u: k,a,b=(0,x),y,v
        elif y==v: k,a,b=(1,y),x,u
        else: assert x+y==u+v;k,a,b=(2,x+y),x,u
        c[k,a]+=sign;c[k,b]-=sign
def signature(p):
    # Adjacent distances plus every diagonal, invariant under all Euclidean isometries.
    def dist(a,b):
        x=a[0]-b[0];y=a[1]-b[1]
        return x*x+y*y+x*y
    M={(a,b):dist(a,b) for i,a in enumerate(p) for b in p[:i]}
    M.update({(b,a):w for (a,b),w in M.items()})
    def cached(q):return tuple(M[b,a] for i,b in enumerate(q) for a in q[:i])
    return min(cached(q[i:]+q[:i]) for q in (p,p[::-1]) for i in range(len(p)))
def verify(ps,side,k,distinct=True,frame=None):
    ps,d=grid(ps);s=side*d
    frame=frame or poly(-s,s,-s,s,-s,s)
    c=Counter();add(c,frame,-1);z=area(frame)
    assert len(ps)==k and z>0
    shapes=Counter();exception=0
    for p in ps:
        p=hull(p)
        assert len(p)>=3 and area(p)*k==z
        add(c,p,1)
        if distinct is not None:shapes[signature(p)]+=1
        if len(p)!=4 or any(p[0][i]+p[2][i]!=p[1][i]+p[3][i] for i in (0,1)):exception+=1
    assert not any(c.values()),'uncancelled boundary'
    if distinct:assert len(shapes)==k
    if distinct==False:assert Counter(shapes.values())==Counter({1:k-4,2:2})
    return exception
def box(x,u,y,v,c=0):
    assert 0<=c<min(u-x,v-y)
    return [(x,y),(u,y),(u,v-c),(u-c,v),(x,v)] if c else [(x,y),(u,y),(u,v),(x,v)]
def cuts(w,h,c,K,A,stop=1,reverse=False):
    x=y=0
    for _ in range(K-stop):
        if reverse:
            u=x+A/(h-y);yield box(x,u,y,h);x=u
        else:
            v=y+A/(w-x);yield box(x,w,y,v);y=v
        reverse=not reverse
    if stop==1:
        yield box(x,w,y,h,c)
    else:
        assert not c and stop in (24,48)
        for j in range(stop//24):
            for a,b,t,u in rects:
                if j or A==Q(3,77):a,b,t,u=t,u,a,b
                t,u=(t+j)/(stop//24),(u+j)/(stop//24)
                if reverse:a,b,t,u=t,u,a,b
                yield box(x+(w-x)*a,x+(w-x)*b,y+(h-y)*t,y+(h-y)*u)
def move(ps,f):
    return [[f(x,y) for x,y in p] for p in ps]
def quad(n):
    n=Q(n);q=int(n*n);c=1/(2*n);s=n+c;t=(1+c*c/2)/s
    out=move(cuts(n,n-c,1,q-1,Q(1)),lambda x,y:(x+y+c-n,n-x))
    out+=move(cuts(n,n-c,1,q-1,Q(1),reverse=True),lambda x,y:(y+c,x-n))
    out+=move(cuts(s,s-t,c,q,Q(1),reverse=True),lambda x,y:(x-n,s-t-x-y))
    out+=move([box(0,s,0,t,c)],lambda x,y:(c-x,x+y-t))
    out+=move([box(0,1,0,1)],lambda x,y:(x+n-1,1-x-y))
    return out
def coprime(n,perfect):
    m,r=divmod(n,3);A=Q(3,n);c=Q(r,n);s=1+c;t=(A+c*c/2)/s
    a=(48 if n==385 else 24) if perfect else 1
    out=move(cuts(1,1-c,0,m,A,a),lambda x,y:(x+y+c-1,1-x))
    out+=move(cuts(1,1-c,0,m,A,24 if perfect else 1,True),lambda x,y:(y+c,x-1))
    out+=move(cuts(s,s-t,c,m+r-1,A,reverse=(r==2)),lambda x,y:(x-1,s-t-x-y))
    out+=move([box(0,s,0,t,c)],lambda x,y:(c-x,x+y-t))
    return out
def sharp(n):
    m,r=divmod(n,3);D=2*(n+r);s=n*D;c=r*D;t=6*n+r*r
    out=[poly(-s,c,-t,s,c-t,c),poly(-s,c,-s,t,-s,-s+t)]
    for u in range(c,s,3*D):
        v=u+3*D
        out+=[poly(u-s,v,0,s,u,v),poly(u,v,-s,0,u-s,v)]
    for u in range(-s+t,c-t,6*n):
        v=u+6*n
        out.append(poly(-s,c,u-c,v+s,u,v))
    return out,s
def main():
    for i in (111,112,113,121,122,123,211,212,213,221,222,223):
        assert verify(read("Side","Side"+str(i)),504,9)>=1
    print("Studies 01-02 all 12 layouts at side 504 OK")
    for k in (12,14,16,18,24,27,48,75,73):
        name='Count'+str(k) if k!=73 else 'Prime73'
        ps=read(name,name);s=max(x for p in ps for x,y in p)
        print(name,'non-parallelograms',verify(ps,s,k))
    ps=read('Local','Gaparm')
    w=max(x for p in ps for x,y in p);h=max(y for p in ps for x,y in p)
    assert w*139==54*h
    verify(ps,1,18,frame=box(0,w,0,h))
    print('Study 06 arm at 139, exact scale and 18 shapes OK')
    for n in [2,*range(4,19)]:
        assert verify(quad(n),n,3*n*n)==4
    print('Study 03 uniform parameter n=2,4..18 and separate n=3 OK')
    for n in range(5,501):
        if n%3:
            ps,s=sharp(n)
            assert verify(ps,s,n,None)==2
    print('Study 19 construction for 5..500 excluding multiples of 3 OK')
    for n in range(11,301):
        if gcd(n,6)==1:assert verify(coprime(n,False),1,n,False)==2
    print('Study 07 unmodified strips, exactly two pairs, 11..300 coprime to six OK')
    count=0
    for m in [*range(24,261),261,300,511,512,1000]:
        n=3*m+1+m%2
        assert verify(coprime(n,True),1,n)==2
        if m<260:count+=n-2
    assert count==100064
    print('Study 07 complete layouts with both exceptions, m=24..261,300,511,512,1000 OK')
    print('Study 07 finite-range parallelograms',count)
if __name__=='__main__': main()
