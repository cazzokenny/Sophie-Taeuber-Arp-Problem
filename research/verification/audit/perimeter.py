"""Exact perimeter and cut check on the twelve side-504 layouts and a prime-order layout."""
from collections import defaultdict, Counter
from itertools import product
from math import gcd, lcm
from sympy import Matrix, zeros, diag, eye
from geometry import read, verify, grid, coprime, area, hull
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

if not __debug__:
    raise SystemExit('Run without -O')


def forms(x, y):
    return (x, x+y, y, -x, -x-y, -y)


def primitive(a):
    d = gcd(*a)
    return tuple(t//d for t in a) if d else tuple(a)


def rank(rows):
    """Integer fraction-free row reduction, retaining a primitive row per pivot."""
    seen = {}
    for x in rows:
        for j in range(len(x)):
            v = x[j]
            if not v:
                continue
            if j not in seen:
                seen[j] = x
                break
            b = seen[j]
            x = primitive([b[j]*w-v*y for w, y in zip(x, b)])
    direct = DomainMatrix.from_list(rows, ZZ).rank() if rows and rows[0] else 0
    assert len(seen) == direct
    return len(seen)


def integers(mat):
    scale = lcm(*(int(x.q) for x in mat))
    result = (mat*scale).tolist()
    assert all(x.is_Integer for r in result for x in r)
    return [list(map(int, r)) for r in result]


def recover(ps, side):
    """Find maximal runs as connected interval components, keeping all outer rows."""
    n = len(ps)
    banks = defaultdict(list)
    for i, polygon in enumerate(ps):
        for a, b in zip(polygon, polygon[1:]+polygon[:1]):
            j, = [j for j in range(6) if forms(*a)[j] == forms(*b)[j] ==
                  max(forms(*p)[j] for p in polygon)]
            h = forms(*a)[j % 3]
            lo, hi = sorted([a, b])
            banks[j % 3, h].append((lo, hi, i, j))
    rid = {}
    runs = []
    for (d, h), cuts in sorted(banks.items()):
        last = None
        for l, r, i, j in sorted(cuts):
            if last is None or last < l:
                runs.append([d, h, l, r])
            last = max(last or r, r)
            runs[-1][3] = last
            assert (i, j) not in rid
            rid[i, j] = len(runs)-1
    frame = {(d, h): i for i, (d, h, *_) in enumerate(runs) if abs(h) == side}
    assert len(frame) == 6
    inner = [i for i, r in enumerate(runs) if abs(r[1]) < side]
    assert len(inner) == len(runs)-6
    ys = []
    shifted = set()
    for p in sorted(set(x for poly in ps for x in poly)):
        on = [j for j, (d, h, l, r) in enumerate(runs) if forms(*p)[d] == h and l <= p <= r]
        tips = [j for j in on if p in runs[j][2:]]
        if len(on) == 3:
            assert len(tips) == 3
            outer = [j for j in on if j not in inner]
            if outer:
                assert len(outer) == 2
                # Resolve the branch at a corner with one zero-length frame extension.
                options = [(i, j, b) for i, poly in enumerate(ps) if p in poly
                           for j in range(6) if (i, j) not in rid and forms(*p)[j] == side
                           for b in [frame[j % 3, forms(*p)[j % 3]]]]
                assert len(options) == 2
                i, j, b = min(options)
                rid[i, j] = b
                shifted.add(p)
            else:
                ys.append(on)
        else:
            assert len(on) == 2 and len(tips) in (1, 2)
            if len(tips) == 2:
                assert all(j not in inner for j in on)
    assert len(inner)+1 == len(ys)+n
    E = zeros(len(ys), len(inner))
    for i, on in enumerate(ys):
        for k in on:
            E[i, inner.index(k)] = (1, -1, 1)[runs[k][0]]
    cols = E.nullspace()
    assert len(cols) == n-1
    L = eye(n)[0, :]
    B = zeros(len(runs), n)
    for j in frame.values():
        B[j, 0] = runs[j][1]//side
    for t, j in enumerate(inner):
        for i, col in enumerate(cols, 1):
            B[j, i] = col[t]
    actual, pars = B.gauss_jordan_solve(Matrix([r[1] for r in runs]))
    assert pars.rows == 0 and actual[0] == side
    return rid, runs, B, actual, L, len(ys), len(shifted)


def test(name, ps, side, perfect):
    n = len(ps)
    ps = [hull(p) for p in ps]
    verify(ps, side, n, perfect)
    rid, runs, B, actual, L, ys, shifts = recover(ps, side)
    P = zeros(n, n)
    Q = []
    deviations = []
    lengths = []
    boundaries = []
    for i, poly in enumerate(ps):
        U = zeros(6, len(runs))
        for j in range(6):
            if (i, j) in rid:
                U[j, rid[i, j]] = 1 if j < 3 else -1
        T = U.copy()
        for j in range(6):
            if (i, j) not in rid:
                assert (i, (j-1) % 6) in rid and (i, (j+1) % 6) in rid
                T[j, :] = U[(j-1) % 6, :]+U[(j+1) % 6, :]
        T = T*B
        assert T*actual == Matrix([max(forms(*v)[j] for v in poly) for j in range(6)])
        ell = zeros(6, n)
        for j in range(6):
            ell[j, :] = T[(j-1) % 6, :]+T[(j+1) % 6, :]-T[j, :]
            if (i, j) not in rid:
                assert ell[j, :].is_zero_matrix
        assert all(v >= 0 for v in ell*actual)
        G = T.T*ell
        assert G == G.T and (actual.T*G*actual)[0] == area(poly)
        Q.append(G)
        lengths.append(ell)
        boundaries.append(U.T*ell)
        assert B.T*boundaries[-1] == G
        x, y, z = [T[j, :]+T[j+3, :] for j in range(3)]
        P[i, :] = x+y+z
        deviations.append(Matrix.vstack(x+y-2*z, x-y, ell[0, :]-ell[3, :]))
    assert sum(Q, zeros(n)) == 6*L.T*L
    assert P.rank() == n
    inverse = P.inv()
    A = [dev*inverse for dev in deviations]
    b = 6*L*inverse
    assert sum((d.T*diag(1, 3, 3)*d for d in A), b.T*b) == eye(n)
    assert (b*P*actual)[0] == 6*side
    J = Matrix.vstack(*(actual.T*q for q in Q))
    assert J.rank() == n
    # All whole-boundary changes cancel at fixed scale. The six frame rows remain separate.
    assert sum(boundaries, zeros(len(runs), n))[:, 1:].is_zero_matrix
    # One common denominator for all rows in each stacked matrix.
    db = integers(Matrix.vstack(*(b[:, 1:] for b in boundaries)))
    lift = J.inv()
    dl = integers(Matrix.vstack(*(ell*lift for ell in lengths)))
    N = len(runs)

    def response(I, H):
        return rank([[row[i]-row[I[0]] for i in I[1:]]
                     for k in H for row in dl[6*k:6*(k+1)]])

    def bankrank(I):
        return rank([[sum(db[i*N+r][j] for i in I) for j in range(n-1)] for r in range(N)])

    census = Counter()
    ids = set(range(n))
    for mask in range(1, 1 << (n-1)):
        I = [i for i in range(n) if mask & (1 << i)]
        H = sorted(ids-set(I))
        a, c = response(I, H), response(H, I)
        rho = bankrank(I)
        assert rho == 1+a+c, (name, I, a, c, rho)
        if n == 11:
            assert rho >= 2
        census[rho] += 1
    assert sum(census.values()) == 2**(n-1)-1
    print(name, 'Y', ys, 'corner resolutions', shifts, 'dimension', n,
          'det(P)', P.det(), 'cuts', sum(census.values()), 'bank ranks', sorted(census.items()), flush=True)
    return census


if __name__ == '__main__':
    counts = Counter()
    for a, b, c in product((1, 2), (1, 2), (1, 2, 3)):
        name = f'Side{a}{b}{c}'
        counts.update(test(name, read('Side', name), 504, True))
    assert sum(counts.values()) == 3060
    ps, L = grid(coprime(11, False))
    eleven = test('Unmodified11', ps, L, False)
    assert sum(eleven.values()) == 1023
    print('Exact isometries 13. All 4083 unordered cuts satisfy the rank formula.')
