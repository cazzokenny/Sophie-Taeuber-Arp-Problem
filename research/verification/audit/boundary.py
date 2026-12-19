"""Study 19. Exact polygon and interval regressions independent of Lean.
Run with Python 3.11+ from the verification directory. No optional modules.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are required.")

P = 119989756886297
L = 39996585628697

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

def row(x, y, w, h):
    return [(x,y), (x+w,y), (x+w,y+h), (x,y+h)]

def square(m, flip):
    # Alternating strips, stopping at the equal final pair.
    a = b = F(1)
    for j in range(m, 1, -1):
        if (m-j) % 2 == 0:
            w = a/j
            a -= w
            r = (a,0,w,b)
        else:
            h = b/j
            b -= h
            r = (0,b,a,h)
        x,y,w,h = r
        yield (y,x,h,w) if flip else r
    yield (0,0,b,a) if flip else (0,0,a,b)

def polygons(n):
    m,r = divmod(n,3)
    c,A = F(r,n),F(3,n)
    S = 1+c
    d = c - (A+c*c/2)/S
    yield 'C', [(-1,d+1),(c,d-c),(c,0),(c-1,1),(-1,1)]
    for flip in (False,True):
        for a,b,w,h in square(m,flip):
            pts = row(c+(1-c)*a,b,(1-c)*w,h)
            if flip:
                yield 'V', [(x,y-1) for x,y in pts]
            else:
                yield 'U', [(z-y,y) for z,y in pts]
    # ξ=c-x and η=1+z. Shorten ξ first, matching Pinned19.turn.
    def chart(pts):
        return [(c-u, v-1-c+u) for u,v in pts]
    X,Y = S,1+d
    for i in range(m+r-2):
        if i%2==0:
            w = A/Y
            X -= w
            pts = row(X,0,w,Y)
        else:
            h = A/X
            Y -= h
            pts = row(0,Y,X,h)
        yield 'E', chart(pts)
    assert X>c and Y>c and X*Y == A+c*c/2
    yield 'D', chart([(c,0),(X,0),(X,Y),(0,Y),(0,c)])

def analyse(poly,n):
    vs = list(zip(poly,poly[1:]+poly[:1]))
    d = [(x-a,y-b) for (a,b),(x,y) in vs]
    cross = [x*v-y*u for (x,y),(u,v) in zip(d,d[1:]+d[:1])]
    assert min(cross)>0 or max(cross)<0
    assert all(x*y*(x+y)==0 for x,y in d)
    assert n*abs(sum(x*v-y*u for (x,y),(u,v) in vs))==6
    spans = tuple((min(t),max(t)) for t in zip(*[(x,y,x+y) for x,y in poly]))
    assert all(-1<=u<v<=1 for u,v in spans)
    # Reconstruct edge words with zero slots to include all missing directions.
    word = [0]*6
    dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    for a,b in d:
        h = max(abs(a),abs(b))
        key = dirs.index((F(a,h),F(b,h)))
        assert word[key]==0
        word[key] = h
    symbol = min(tuple(w[i:]+w[:i]) for w in (word,word[::-1]) for i in range(6))
    return spans,symbol

def no_overlap(spans):
    # Feasibility of two strict triples of support inequalities.
    for u,v in combinations(spans,2):
        (a,b),(c,d),(e,f) = [(max(i,k),min(j,l)) for (i,j),(k,l) in zip(u,v)]
        if a<b and c<d and e<f and max(e,a+c)<min(f,b+d):
            return False
    return True

def checked(n):
    m,r = divmod(n,3)
    c = F(r,n)
    polys = list(polygons(n))
    assert len(polys)==n
    data = [analyse(v,n) for _,v in polys]
    boxes = [v for v,_ in data]
    assert no_overlap(boxes) and not no_overlap([boxes[0],boxes[0]])
    assert sum(F(3,n) for _ in data)==3
    seen = Counter()
    for (tag,_),((a,b),(l,h),(u,v)) in zip(polys,boxes):
        bottom,top = b+l-u, v-a-h
        k = 0 if u==a+l and v==b+h else 1 if u==a+h and v==b+l else 2 if u==b+l and v==a+h else 3
        label = ['V','U','E','C' if bottom<top else 'D'][k]
        assert tag==label
        seen[label] += 1
        if label=='V':
            assert b<=1 and a>=c and h<=0
        if label=='U':
            assert v<=1 and u>=c and l>=0
        if label=='C':
            assert a==-1 and b==v==c and l==u-c and h==1 and u<0 and (bottom,top)==(0,c)
        if label in ('D','E'):
            assert b<=c and v<=boxes[0][2][0]
        if label=='D':
            assert l==u==-1 and b==c and (bottom,top)==(c,0)
    assert seen == Counter(C=1,U=m,V=m,E=m+r-2,D=1)
    if n%2 and n>=11:
        assert sorted(Counter(sym for _,sym in data).values())==[1]*(n-4)+[2,2]
    return n

def ord_at(q,u):
    def val(n):
        assert n>0
        j=0
        while n%q==0:
            j+=1
            n//=q
        return j
    return val(u.numerator)-val(u.denominator)

def thresholds():
    tests=0
    for q in (7,11,13,17,19,23,29,31,37,41):
        for m in range(q+1,2*q):
            x=y=F(1)
            for j in range(m,1,-1):
                assert x*y*m==j and 0<x<=y and m*x*(y-x)<1
                u,v=ord_at(q,x),ord_at(q,y)
                if j>q:
                    assert (u,v)==(0,0)
                elif j==q:
                    assert (u,v)==(1,0)
                else:
                    assert sorted([u,v])==[-1,1]
                tests+=1
                x,y=y-1/(m*x),x
    return tests

if __name__=='__main__':
    assert P//3-L==68 and L<P//3<2*L
    assert all(map(prime,[P,P+2,L]))
    r=6324286
    assert 3*P*r*r<=(P+2*r)**2 and 3*P*(r+1)**2>(P+2*r+2)**2
    print('Primes P, P+2, L, gap 68 and the two adjacent squared inequalities passed.')
    examples=[checked(n) for n in range(5,102) if n%3]
    print('Prescribed-pentagon examples:',len(examples),'polygons:',sum(examples))
    print('Exact areas, strict convexity, containment, disjoint interiors, arm counts, signs, and dihedral shape checks passed.')
    print('Alternating scale and prime valuation states:',thresholds())
