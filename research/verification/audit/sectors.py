"""Cross-check the eight cycle rows, core geometry and original strip totals."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
DIR = HERE / "sector15"
SRC = HERE.parent / "src" / "Plus"
P = 119989756886297
D = 4 * P
A = Q(3, P)
M = (1 << 89) - 1
INV = [0, 1]


def residue(r):
    return r.numerator * pow(r.denominator, -1, M) % M


def points(x0, y0, x1, y1):
    return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]


def inspect(vertices, box):
    u, v = box
    assert all(0 <= a <= u and 0 <= b <= v for a, b in vertices)
    lengths = []
    area = 0
    for (x, y), (a, b) in zip(vertices, vertices[1:]+vertices[:1]):
        dx, dy = a-x, b-y
        assert (dx or dy) and dx*dy*(dx+dy) == 0
        assert all(dx*(t-y) > dy*(s-x) for s, t in vertices
                   if (s, t) not in ((x, y), (a, b)))
        lengths.append(max(abs(dx), abs(dy)))
        area += x*b-y*a
    assert area == 2*A
    axes = list(zip(*[(x, y, x+y) for x, y in vertices]))
    return tuple(sorted(lengths)), [(min(v), max(v)) for v in axes]


def check_cycle(row):
    n, k, *d = row
    assert len(d) == 6 and n == 12*k and d[-1] == 4*n
    assert D > d[0] and all(a > b for a, b in zip(d, d[1:]))
    assert gcd(d[0], D) == 1 and 24*k*k < P
    ws = []
    for a, b, c in zip(d[-1:]+d[:-1], d, d[1:]+d[:1]):
        ell = D+b-a-c
        area2 = b*(2*ell+b)-max(b-a, 0)**2-max(b-c, 0)**2
        mass, rest = divmod(P*area2, 6*D*D)
        assert ell > 0 and rest == 0 and mass > 0
        ws.append(mass)
    assert sum(ws) < P and ws[-1] == k and D+2*d[-1]-d[0]-d[-2] == P+24*k
    skip = P//(2*k*k)
    assert 2*k*k*skip < P
    return D*k*(skip+1)


def stronger(siblings, directions, sums):
    # A differing residue proves inequality. Every inverse is checked.
    used = {residue(q) for q in sums}
    assert len(used) == 137 and len(siblings) == len(directions)
    for (m, a, b), flag in zip(siblings, directions):
        assert flag in '01' and m >= 3 and a*b == m*A
        x, y = map(residue, (a, b) if flag == '0' else (b, a))
        while len(INV) <= m:
            j = len(INV)
            INV.append(pow(j, -1, M))
            assert j*INV[j] % M == 1
        for j in range(m, 1, -1):
            h = y*INV[j] % M
            key = (x+h) % M
            assert key not in used
            used.add(key)
            x, y = (y-h) % M, x
        assert (x+y) % M == key
    return len(used)+3


def check_plan(name, record, strip):
    k, n, flag, num, den, *path = record
    assert n == 139 and flag in (0, 1) and den > 0
    w = Q(12*k, P)
    r = Q(1, 4)+w/2
    start = (k-1)*A/w
    assert w*(r-w/2) == k*A and r-start > w
    assert w*(r-start-w/2) == A
    x, y = w, start
    siblings, tiles, moves = [], [], []
    weight = k-1
    route = path+[n]+list(range(n-1, 2, -1))
    for i, z in enumerate(route):
        assert x*y == weight*A and 0 < z < weight
        core = weight <= n
        along_x = weight % 2 == flag if core else i % 2 == 1
        m = weight-z
        if along_x:
            a, b = m*A/y, y
            x -= a
            if core:
                tiles.append(points(x, 0, x+a, b))
        else:
            a, b = x, m*A/x
            y -= b
            if core:
                tiles.append(points(0, y, a, y+b))
        assert a*b == m*A and x*y == z*A
        if not core:
            siblings.append((m, a, b))
        if z == n:
            middle = (x, y)
        moves.append((x, y, m, a, b))
        weight = z
    s = Q(12*num, P*den)
    t = A/s-s/2
    assert 0 < s < x and 0 < t and s+t < y and s != w
    tiles.extend([[(0, 0), (s, 0), (s, t), (0, t+s)], points(s, 0, x, t),
                  [(s, t), (x, t), (x, y), (0, y), (0, s+t)]])
    assert len(tiles) == n and middle[0]*middle[1] == n*A
    signatures, bounds = zip(*(inspect(tile, middle) for tile in tiles))
    assert len(set(signatures)) == n
    for aa, bb in combinations(bounds, 2):
        assert any(x1 <= y0 or y1 <= x0
                   for (x0, x1), (y0, y1) in zip(aa, bb))
    sums = {sum(q)/2 for q in signatures[:-3]+signatures[-2:-1]}
    assert len(sums) == n-2 and sum(m for m, _, _ in siblings)+n+1 == k
    # Match every numeral of the parallel-strip variant carried by Lean.
    source = (SRC / ('NarPlan'+name+'.lean')).read_text()
    body = source.split(': Code :=', 1)[1].split('theorem', 1)[0]
    tokens = iter(re.findall(r'-?[0-9]+|true|false', body))
    N = int(next(tokens))
    assert N > 0 and N % (D*k) == 0

    def read(*values):
        for v in values:
            assert int(next(tokens)) == v*N

    read(A*N, w, r, w, start)
    for i, (u, v, m, a, b) in enumerate(moves):
        if i == len(siblings):
            read(*middle)
        read(u, v)
        f, g = int(next(tokens)), int(next(tokens))
        assert int(next(tokens)) == m
        orient = next(tokens)
        assert orient in ('true', 'false')
        assert (f, g) == ((N*a, N*b/m) if orient == 'true' else (N*a/m, N*b))
        assert f*g == A*N*N
        if m > 1:
            assert Q(f+g, N) not in sums
    read(x, y, s, t)
    assert next(tokens, None) is None
    i, b, turns, total = strip
    assert int(i) == k and int(b) == len(siblings)
    alt = stronger(siblings, turns, sums)
    assert alt == k-len(siblings) == int(total)
    return len(str(N)), len(siblings), alt


def main():
    rows = [list(map(int, l.split())) for l in (DIR/'eight.txt').read_text().splitlines()]
    paths = [list(map(int, l.split())) for l in (DIR/'paths.txt').read_text().splitlines()]
    strips = [l.split() for l in (DIR/'strips.txt').read_text().splitlines()]
    names = 'Alpha Beta Three Four Five Six Seven Eight'.split()
    assert len(rows) == len(paths) == len(strips) == 8
    assert len({v[1] for v in rows}) == 8
    lower = []
    print('k  lower_bound  digits_N  side_boxes  alternative_classes')
    for row, route, strip, name in zip(rows, paths, strips, names):
        assert row[1] == route[0]
        floor = check_cycle(row)
        lower.append(floor)
        print(row[1], floor, *check_plan(name, route, strip), flush=True)
    assert min(lower) == 17057310915913135760424
    assert min(D*v[1] for v in rows) == 122266682512971371872
    print('8 core boxes, 1112 core polygons, all outer plans and 8 alternate counts passed.')


if __name__ == '__main__':
    main()
