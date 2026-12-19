"""Independent finite examples for Study 05 and integral checks for Study 09.
Only the rectangular input data are read from Lean. Python 3.9 or later.
"""
import ast
import re
from itertools import product, permutations, combinations
from math import gcd, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def doubling_check():
    curves = points = halves = exceptions = 0
    for p in (5, 7, 11, 13, 17, 19):
        roots = [[] for _ in range(p)]
        for x in range(p):
            roots[x*x % p].append(x)
        for a, b in permutations(range(1, p), 2):
            curves += 1
            pts = [(x, y) for x in range(p) for y in roots[x*(x+a)*(x+b) % p]]
            pre = {w: set() for w in pts + [None]}
            pre[None].add(None)
            for u, v in pts:
                if v == 0:
                    pre[None].add((u, v))
                    continue
                slope = (3*u*u + 2*(a+b)*u + a*b)*pow(2*v, -1, p) % p
                x = (slope*slope-a-b-2*u) % p
                y = (slope*(u-x)-v) % p
                pre[x, y].add((u, v))
            assert pre[None] == {None, (0, 0), (p-a, 0), (p-b, 0)}
            for x, y in pts:
                points += 1
                if y == 0:
                    exceptions += 1
                d = x if x else a*b % p
                e = (x+a) % p if x != p-a else x*(x+b) % p
                model = {}
                for r, s, t in product(roots[x], roots[(x+a) % p], roots[(x+b) % p]):
                    if r*s*t % p != y:
                        continue
                    alpha = r if x else s*t % p
                    beta = s if x != p-a else r*t % p
                    u = (r+s)*(r+t) % p
                    v = u*(s+t) % p
                    assert v and (alpha, beta) not in model
                    model[alpha, beta] = (u, v)
                    slope = (3*u*u + 2*(a+b)*u + a*b)*pow(2*v, -1, p) % p
                    assert tuple((slope-v*pow(u+c, -1, p)) % p for c in (0, a, b)) == (r, s, t)
                assert set(model) == set(product(roots[d], roots[e]))
                assert len(model) == len(pre[x, y]) and set(model.values()) == pre[x, y]
                halves += len(model)
                for (alpha, beta), (u, v) in model.items():
                    for c, key in ((a, (-alpha % p, beta)), (0, (alpha, -beta % p))):
                        slope = v*pow(u+c, -1, p) % p
                        j = (slope*slope-a-b-u+c) % p
                        assert (j, -slope*(j+c) % p) == model[key]
    print(curves, 'split cubics,', points, 'finite fibres,', exceptions, 'finite branch points.')
    print(halves, 'finite halves recovered with both translations verified.')


def determinant(m):
    # Fraction-free elimination. Both matrices here are positive definite.
    a = [row.copy() for row in m]
    div = 1
    for k in range(len(a)-1):
        assert a[k][k] > 0
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j], rem = divmod(a[k][k]*a[i][j]-a[i][k]*a[k][j], div)
                assert not rem
        div = a[k][k]
    return a[-1][-1]


def frame_check():
    raw = (Path(__file__).resolve().parents[1]/'src/Poly/FrameData.lean').read_text()
    def data(key):
        if key == "potentials":
            return ast.literal_eval(raw.split("def potentials", 1)[1].split(":=", 1)[1].split("end Poly.Frame")[0].strip())
        return ast.literal_eval(re.search('def '+key+r' .*?:= *([^\n]+)', raw).group(1))
    rect = data('coords')
    assert len(rect) == 24
    xs = sorted({t for x, y, w, h in rect for t in (x, x+w)})
    ys = sorted({t for x, y, w, h in rect for t in (y, y+h)})
    assert len(xs) == 14 and len(ys) == 13
    a = [(0, 13)]+[(xs.index(x), xs.index(x+w)) for x, y, w, h in rect]
    b = [(12, 0)]+[(ys.index(y), ys.index(y+h)) for x, y, w, h in rect]
    assert a == data('hEdge') and b == data('vEdge')
    corners = {}
    for i, (xx, yy) in enumerate(zip(a, b)):
        for x, y in product(xx, yy):
            sign = (1 if x == xx[1] else -1)*(1 if y == yy[1] else -1)
            corners.setdefault((x,y), {})[i] = sign
    assert len(corners) == 50 and all(sorted(v.values()) == [-1, 1] for v in corners.values())
    def components(edges):
        groups = [{i} for i in range(25)]
        for i, j in edges:
            u, v = [next(g for g in groups if t in g) for t in (i, j)]
            if u != v:
                groups.remove(v)
                u.update(v)
        return sorted(groups, key=len)
    assert len(components(corners.values())) == 1
    for (x, y), ends in corners.items():
        groups = components(v for (r,s), v in corners.items()
                            if (x,s) not in corners or (r,y) not in corners)
        assert [len(g) for g in groups] == [1, 1, 23]
        assert groups[0] | groups[1] == set(ends)
    print('50 changing-corner tests with components 1, 1, 23 passed.')
    def columns(edges, n):
        return [[int(k == v)-int(k == u) for u, v in edges] for k in range(1,n)]
    def dot(x,y):
        return sum(i*j for i,j in zip(x,y))
    X, Y = columns(a,14), columns(b,13)
    assert all(dot(x,y) == 0 for x,y in product(X,Y))
    for M in (X,Y):
        G = [[dot(x,y) for x in M] for y in M]
        assert determinant(G) == 296350
    T = [[p[j]-p[i] for i,j in a] for p in data('potentials')]
    assert len(T) == 25
    assert all(dot(T[i], x) == 296350*x[i] for i in range(25) for x in X)
    assert all(T[i][j] == T[j][i] for i,j in product(range(25),repeat=2))
    T.append([0]*25)
    alpha = [row[0] for row in T]
    f = {i:prod(alpha[i]-alpha[j] for j in range(1,26) if j != i) for i in range(1,25)}
    cap = 34927200000
    for i,j in combinations(range(1,26),2):
        g = gcd(alpha[i]-alpha[j], *(f[h]*(T[i][h]-T[j][h]) for h in f))
        assert g and not cap % g
    for q in (2,3,5,7,11,13,17,19,23):
        while cap % q == 0:
            cap //= q
    assert cap == 1
    print('Both Gram cofactors 296350 and all 300 gcd bounds verified.')


if __name__ == '__main__':
    doubling_check()
    frame_check()
