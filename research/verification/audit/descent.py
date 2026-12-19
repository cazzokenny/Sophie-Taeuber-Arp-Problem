"""Independent finite and geometric checks for the Study 05 supplement.
Run with Python 3.11+. All polygon computations use rational coordinates.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

def codes(p, i, j, modulus):
    # Enumerate all three half-sums directly. No root list or decoder.
    prime = 2 if modulus == 8 else 3
    def possibilities(u, v, k):
        if u % prime == v % prime == 0:
            return ()
        core = next(6*k//(a*a) for a in range(isqrt(6*k), 0, -1) if 6*k % (a*a) == 0)
        return [d for d in range(-core, core+1) if d and core % d == 0
                and (u % prime == 0 or (d-u) % modulus == 0)
                and (v % prime == 0 or (p*(core//d)-v) % modulus == 0)]
    result = set()
    for a, b, c in product(range(modulus), repeat=3):
        if (a+b-c) % prime == 0:
            continue
        if not any((a*(c-b)-6*i*p*t*t) % modulus == (c*(b-a)-6*j*p*t*t) % modulus == 0
                   for t in range(modulus)):
            continue
        result.update(product(possibilities(a,c-b,i), possibilities(b,c-a,i+j), possibilities(c,b-a,j)))
    return result

def normalized(p,i,j):
    choices = codes(p,i,j,8) & codes(p,i,j,3)
    valid = {v for v in choices if len({pow(x,(p-1)//2,p) for x in v}) == 1}
    assert all(tuple(-x for x in v) in valid for v in valid)
    return {v for v in valid if v[0] > 0}

def local():
    sample = [73,29,31,11,13,17,19,23]
    assert all(all(p % d for d in range(2,isqrt(p)+1)) for p in sample)
    rows = []
    low = 0
    for p in sample:
        out = []
        for i,j in [(1,1),(2,2),(1,2),(2,1)]:
            got = normalized(p,i,j)
            if len(got) == 1:
                assert got == {(1,1,1)}
                low += 1
            out.append(4*len(got))
        rows.append(out)
    assert rows == [[32,16,16,16],[8,8,16,4],[4,8,8,8],[4,4,8,8],
                    [8,8,4,4],[8,4,4,4],[4,4,8,8],[16,8,8,8]]
    assert low == 11
    assert normalized(47,1,1) == {(1,1,1),(6,3,2),(1,3,6),(6,1,3)}
    print('32 normalized entries checked by direct half-sum enumeration. Eleven exclusions.')

def at47():
    qr = {x*x % 47 for x in range(1,47)}
    assert {1,2,3,6,24} <= qr and 46 not in qr
    for a,b,k,u,v,sign in [(3,6,6,2,7,1),(2,6,12,9,11,-1),
                            (2,3,6,3,10,-1),(6,3,12,2,14,1),
                            (2,1,1,1,7,1),(1,12,1,1,2,1),(1,6,1,7,4,1)]:
        assert b*v*v - a*u*u == 47*k
        assert ((2*b*v)%47 in qr) == (sign == 1)
    for x,y,z in product(range(1,47),qr,qr):
        if (6*z*z-x*x)%47 or (y*y-2*x*x)%47:
            continue
        assert (24*z-y)%47 == 0
        assert any((7*w-24*z)%47 == (7*y-2*w)%47 == 0 for w in [x,-x])
    # Retain z as an independent variable and test both linear forms.
    allowed = {d*r*r % 16 for d in [1,2,3,6] for r in range(16)}
    active = final = 0
    for x,y,z,t in product(range(1,16,2),range(1,16,2),range(0,16,2),range(1,16,2)):
        if (6*z*z-x*x-47*t*t)%32 or (y*y-2*x*x-47*t*t)%32:
            continue
        active += 1
        if all((u+s*47*t)%16 in allowed for u in (7*y+2*x,24*z+7*x) for s in (-1,1)):
            final += 1
    assert active and not final
    print('Seven conic base points checked. Modulo 32,',active,'quadruples before the linear tests and',final,'after.')

def clip(points, f):
    out = []
    for a,b in zip(points,points[1:]+points[:1]):
        fa, fb = f(*a), f(*b)
        if fa >= 0:
            out.append(a)
        if fa*fb < 0:
            out.append(tuple(u+(v-u)*fa/(fa-fb) for u,v in zip(a,b)))
    return out

def edges(poly):
    return list(zip(poly,poly[1:]+poly[:1]))

def area(poly):
    return sum(x*y1-y*x1 for (x,y),(x1,y1) in edges(poly))/Q(2)

def word(poly):
    l = []
    for (a,b),(c,d) in edges(poly):
        x, y = c-a, d-b
        assert (x or y) and x*y*(x+y) == 0
        l.append(x*x+x*y+y*y)
    return min(tuple(s[i:]+s[:i]) for s in (l,l[::-1]) for i in range(len(s)))

def check_shape(p,i,j,X,Y,Z,D):
    x,y,z = [Q(m,D) for m in (X,Y,Z)]
    assert (y*y-x*x,z*z-y*y) == (6*p*i,6*p*j)
    if p != 47:
        x,y,z = [abs(t**4-(a*a-t*t)*(b*b-t*t))/(2*x*y*z) for t,a,b in [(x,y,z),(y,x,z),(z,x,y)]]
    assert (y*y-x*x,z*z-y*y) == (6*p*i,6*p*j)
    x,y,z = [t/p for t in [x,y,z]]
    A = Q(3,p)
    h, d = z-x,z-y
    w = (1+i+j)*A/h
    box = [(Q(0),Q(0)),(h,Q(0)),(h,w),(Q(0),w)]
    low = clip(box,lambda a,b:z-a-b)
    tiles = [clip(box,lambda a,b:a+b-z)]
    for sub,weight,width in [(clip(low,lambda a,b:d-a),j,d),(clip(low,lambda a,b:a-d),i,h-d)]:
        if weight == 2:
            tiles.append(clip(sub,lambda a,b:A/width-b))
            sub = clip(sub,lambda a,b:b-A/width)
        tiles.append(sub)
    assert len(tiles) == 1+i+j and len(set(map(word,tiles))) == len(tiles)
    assert sum(map(area,tiles)) == area(box)
    assert all(len(t) == 4 and area(t) == A for t in tiles)
    for q,t in enumerate(tiles):
        for r in tiles[:q]:
            common = t
            for (a,b),(c,d) in edges(r):
                common = clip(common,lambda x,y:(c-a)*(y-b)-(d-b)*(x-a))
            assert area(common) == 0
    contained = all(max(abs(a-h/2),abs(b-w/2),abs(a+b-(w+h)/2)) <= 1
                    for t in tiles for a,b in t)
    assert contained == (p != 11)
    print('p',p,'tiles',len(tiles),'dimensions',h,w,'centered fit',contained)

if __name__ == '__main__':
    local()
    at47()
    for seed in [(11,2,1,101,251,299,20),(13,1,1,623,677,727,30),
                 (17,1,1,2399,2501,2599,70),(23,1,1,527,577,623,20),
                 (47,1,2,1103,1153,1247,20),(73,1,1,527,2977,4177,140)]:
        check_shape(*seed)
    print('Six exact polygon checks passed.')
