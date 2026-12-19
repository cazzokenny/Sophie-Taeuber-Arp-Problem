"""Exact regression tests for the cut proof, gluing and forced copies.

Uses only Python's standard library. Test instances include repeated tiles.
They test the hypotheses of B and E, not existence of a perfect tiling.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O so the assertions are active.")

def rectangle(x,y,w,h):
    return [(x,y),(x+w,y),(x+w,y+h),(x,y+h)]

def split_square(n,first):
    x=y=F(0)
    for j in range(n,1,-1):
        if (j%2==1)==first:
            u=(1-x)/j
            yield x,y,u,1-y
            x+=u
        else:
            v=(1-y)/j
            yield x,y,1-x,v
            y+=v
    yield x,y,1-x,1-y

def stretch(box,c,top):
    x,y,w,h=box
    u=c+(1-c)*x
    return [(a-b,b) if top else (a,b-1) for a,b in rectangle(u,y,(1-c)*w,h)]

def central(p,j):
    # Produce a centre by slicing from opposite ends of two columns.
    m,r=divmod(p,3)
    A=F(3,p); c=F(r,p); S=1+c
    for right,n in enumerate([j,m+r-j]):
        w=(n*A+c*c/2)/S
        h=A/w
        def at(points):
            return [(c-x,x-z) if right else (x-1,z-x) for x,z in points]
        for i in range(n-1):
            yield at(rectangle(0,h*i,w,h))
        y=(n-1)*h
        yield at([(0,y),(w,y),(w,S),(c,S),(0,S-c)])

def supports(poly):
    return tuple((min(k),max(k)) for k in zip(*[(x,y,x+y) for x,y in poly]))

def shape(poly):
    edges=list(zip(poly,poly[1:]+poly[:1]))
    ds=[(a-x,b-y) for (x,y),(a,b) in edges]
    assert all(x*y*(x+y)==0 for x,y in ds)
    cross=[u*y-v*x for (u,v),(x,y) in zip(ds,ds[1:]+ds[:1])]
    assert min(cross)>0 or max(cross)<0
    return tuple(sorted(max(abs(x),abs(y)) for x,y in ds))

def valid(polys,p):
    if len(polys)!=p:return False
    for P in polys:
        A=sum(x*b-y*a for (x,y),(a,b) in zip(P,P[1:]+P[:1]))
        if p*abs(A)!=6:return False
    H=[supports(P) for P in polys]
    return (all(-1<=a<b<=1 for h in H for a,b in h) and
       all(any(b<=x or y<=a for (a,b),(x,y) in zip(h,k)) for h,k in combinations(H,2)))

def check_square(sq,n):
    assert len(sq)==n and all(w*h*n==1 for x,y,w,h in sq)
    cuts=sorted({u for x,y,w,h in sq for u in (x,x+w)})
    assert cuts[0]==0 and cuts[-1]==1
    for a,b in zip(cuts,cuts[1:]):
        y0=0
        for y,h in sorted((y,h) for x,y,w,h in sq if x<=a<b<=x+w):
            assert y==y0
            y0+=h
        assert y0==1

def residue(x,q):
    assert x.denominator%q
    return (x.numerator*pow(x.denominator,-1,q))%q

def frame(p,j,mid):
    q=p+2;c=F(2,p);S=1+c
    boxes=[]
    for P in mid:
        (a,b),_,(e,f)=supports(P)
        cost=2 if len(P)==5 else 3
        boxes.append((a+1,b+1,e+1,f+1,cost))
        assert p*(b-a)*(f-e)==(3+F(2,p) if cost==2 else 3)
        assert residue(p*(b-a)*(f-e)-cost,q)==0
    assert sum(b[-1] for b in boxes)==q
    cut=(F(3*j,p)+c*c/2)/S
    assert all(b<=cut or a>=cut for a,b,_,_,_ in boxes)
    # Independently sweep all compressed cells of the completed square.
    xx=sorted({0,S}|{v for B in boxes for v in B[:2]})
    zz=sorted({0,S}|{v for B in boxes for v in B[2:4]})
    for x,z in product(xx[:-1],zz[:-1]):
        assert sum(a<=x<b and e<=z<f for a,b,e,f,_ in boxes)==1
    # A nonlinear test on both sides of the seam, before the modular reduction.
    for op in (min,max):
        for T in [lambda z:z**3-3*z,lambda z:z+1 if z==S else z*z]:
            lhs=sum((op(b,cut)-op(a,cut))*(T(f)-T(e)) for a,b,e,f,_ in boxes)
            assert lhs==(op(S,cut)-op(0,cut))*(T(S)-T(0))
        selected=[B for B in boxes if op(B[1],cut)>op(B[0],cut)]
        assert 0<sum(b[-1] for b in selected)<q
        assert all(residue(f-e,q)==0 for _,_,e,f,_ in selected)

def test(p,j):
    n=p//3;c=F(2,p);W=1-c
    sheets=[list(split_square(n,i)) for i in (False,True)]
    arms=[[stretch(B,c,top) for B in l] for top,l in enumerate(sheets)]
    mid=list(central(p,j))
    group=arms[0]+arms[1]+mid
    assert valid(group,p)
    R=prod(F(d-1,d) for d in range(3,n+1,2)); T=1/(n*R)
    expect=[tuple(sorted([W*u,W*u,v,v])) for u,v in ((R,T),(T,R))]
    assert expect[0]!=expect[1]
    cnt=Counter(map(shape,group))
    assert all(cnt[z]==2 for z in expect)
    assert sorted(len(P) for P in group)==[4]*(p-2)+[5]*2
    for top,l in enumerate(arms):
        inverses=[]
        for P in l:
            X,(a,b),Z=supports(P)
            lo,hi=Z if top else X
            inverses.append(((lo-c)/W,a if top else a+1,(hi-lo)/W,b-a))
        assert inverses==sheets[top]
        check_square(inverses,n)
        assert len({x[2] for x in inverses})==n-1
    frame(p,j,mid)
    rot=group
    for _ in range(6):
        rot=[[(-y,x+y) for x,y in P] for P in rot]
        assert valid(rot,p) and Counter(map(shape,rot))==cnt
    assert rot==group
    # Reject duplicating one tile while omitting another of equal area.
    assert not valid(group[:-1]+[group[0]],p)
    # The sum of the two horizontal strip lengths need not be tested
    # through floating point, even for composite denominators.
    assert W==n*F(3,p)

def charges():
    # Account explicitly for the extra unit at the top even in the
    # limiting case. Include the endpoint and rational interior values.
    n=0
    for p in [11,17,23,29,41,47,59,71,83,89,101,107,113,131,137,149]:
        for s in range(2,81,2):
            for u in range(s//2,s):
                k=F(s*s,p*u)
                assert 5*k<2*u
                assert p*k*2*u==2*s*s<3*s*s
                assert p*k*(2*s+2*u)<=6*s*s and p*(k*(2*s+2*u)-1)<6*s*s
                assert (p*k*(2*s+2*u)==6*s*s)==(2*u==s)
                n+=1
    return n

cases=0
for p in (11,17,29,41,59,71,101):
    n=p//3
    for j in sorted({1,2,n//2+1,n-1,n+1}):
        test(p,j);cases+=1
print('Exact equality examples:',cases,'including both terminal orientations and',6*cases,'rotations')
print('Two congruent occurrences of each terminal shape, completed frames, both half-frame tests, inverse maps and bad-cover controls passed.')
print('Area bounds at integer scales with rational k:',charges())

# A separate construction for C and D with genuinely alternating cuts.
# The rational coordinates here have outer side 1. The Lean construction
# uses outer side p before simultaneous denominator clearing.
def alternate(p,j):
    n=p//3
    A=F(3,p); c=F(2,p); S=1+c
    for right,r in enumerate([j,n+2-j]):
        w,h=(r*A+c*c/2)/S,S
        def at(points):
            return [(c-x,x-z) if right else (x-1,z-x) for x,z in points]
        for rem in range(r,1,-1):
            assert w*h==rem*A+c*c/2 and c<w<S and c<h<=S
            if (r-rem)%2==0:
                step=A/w
                yield at(rectangle(0,S-h,w,step))
                h-=step
            else:
                step=A/h
                yield at(rectangle(w-step,S-h,step,h))
                w-=step
        assert c<w<S and c<h<S and w*h==A+c*c/2
        yield at([(0,S-h),(w,S-h),(w,S),(c,S),(0,S-c)])

def fingerprint(polys):
    # Permute vertices and pieces freely. Compare all 12 outer symmetries.
    def turn(P):
        return [(-y,x+y) for x,y in P]
    def key(Ps):
        return tuple(sorted(tuple(sorted(P)) for P in Ps))
    keys=[]
    for _ in range(6):
        keys.extend((key(polys),key([[(y,x) for x,y in P] for P in polys])))
        polys=[turn(P) for P in polys]
    return min(keys)

def order_at(x,q):
    assert x>0
    def val(a):
        n=0
        while a%q==0:
            a//=q;n+=1
        return n
    return val(x.numerator)-val(x.denominator)

def verify_family(p):
    n=p//3;c=F(2,p);S=1+c
    arms=[stretch(B,c,i) for i in (False,True) for B in split_square(n,i)]
    distinct=set()
    allscales=set()
    for j in range(2,n,2):
        mid=list(alternate(p,j));tiles=mid+arms
        assert valid(tiles,p)
        assert Counter(map(len,tiles))=={4:p-2,5:2}
        # Sorted edge lengths give a necessary test for congruence.
        # Each repeated pair also consists of two translates, verified below.
        groups=Counter(map(shape,tiles))
        assert Counter(groups.values())=={1:p-4,2:2}
        def based(P):
            a,b=min(P)
            return sorted((x-a,y-b) for x,y in P)
        for start in (0,n):
            assert based(arms[start+n-1])==based(arms[start+n-2])
        boxes=[(a+1,b+1,e+1,f+1) for (a,b),_,(e,f) in map(supports,mid)]
        def seams(B):
            return {u for a,b in B for u in (a,b) if 0<u<S and
                    all(r<=u or u<=l for l,r in B)}
        cut,=seams([B[:2] for B in boxes])
        assert not seams([B[2:] for B in boxes])
        assert sum(b<=cut for a,b,e,f in boxes)==j
        for a,b,e,f in boxes:
            assert order_at(b-a,p+2)==-1 and order_at(f-e,p+2)==1
            assert (order_at(b-a,2)>0)==(b<=cut)
        assert all(order_at(t,p+2)==0 for P in arms for t in shape(P))
        for P in tiles:
            allscales.update(u.denominator for v in P for u in v)
        distinct.add(fingerprint(tiles))
    assert len(distinct)==(n-1)//2
    from math import lcm
    d=lcm(*allscales)
    assert all((x*d).denominator==1 for k in distinct for P in k for v in P for x in v)
    return len(distinct),d.bit_length()

num=pieces=0
for prime in (11,17,29,41,59,71,101,107):
    count,bits=verify_family(prime)
    num+=count;pieces+=count*prime
    print('p',prime,'inequivalent layouts',count,'common side bit length',bits)
assert (num,pieces)==(66,5154)
print('Alternating examples:',num,'tiles:',pieces,'dihedral images compared:',num*12)
print('Exact areas, separation, two translated pairs, unique split, valuations and shared scales passed.')

# Section 15. In both axes, test every endpoint class at both thresholds.
# An interval in one class forces the entire family into the class.
def test_thresholds(p,mid):
    q=p+2
    S=F(q,p)
    boxes=[(a+1,b+1,e+1,f+1,2 if len(P)==5 else 3)
           for P in mid for (a,b),_,(e,f) in [supports(P)]]
    orders={(order_at(b-a,q),order_at(f-e,q)) for a,b,e,f,_ in boxes}
    assert orders=={(-1,1)}
    tested=0
    for swapped in (False,True):
        L=[(a,b,f-e,c) if not swapped else (e,f,b-a,c) for a,b,e,f,c in boxes]
        for modulus in (q,q*q):
            # Group rational endpoints by exact membership of (x-u)/modulus
            # in the local ring. Never reduce a nonunit denominator modulo q.
            def same(x,u):
                return F(x-u,modulus).denominator%q!=0
            endpoints={v for a,b,_,_ in L for v in (a,b)}
            while endpoints:
                u=min(endpoints)
                inside={v for v in endpoints if same(v,u)}
                endpoints-=inside
                def masked(v):
                    return 0 if v in inside else v-u
                score=F(0)
                live=0
                for a,b,w,c in L:
                    pay=p*w*(masked(b)-masked(a))
                    cost=0 if a in inside and b in inside else c
                    assert residue(pay,q)==cost
                    live+=cost
                    score+=pay
                assert score==p*S*(masked(S)-masked(F(0)))
                assert live in (0,q) and residue(score,q)==0
                if live==0:
                    assert modulus==q and 0 in inside and S in inside
                tested+=1
    return tested

checks=sum(test_thresholds(p,list(alternate(p,j)))
           for p in (11,17,29,41,59,71,101,107) for j in range(2,p//3,2))
print('Completed-frame tests with exact endpoint classes and both thresholds:',checks)
