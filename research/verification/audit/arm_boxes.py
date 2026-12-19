"""Reconstruct the small arms and check rational roots without Lean tables."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def divisors(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if d*d != n:
                yield n//d


def square(q):
    return (q >= 0 and isqrt(q.numerator)**2 == q.numerator and
            isqrt(q.denominator)**2 == q.denominator)


def forks(w, h, area, i, j):
    # x^2(w-x) = 2A(jw-(i+j)x). Use the primitive polynomial.
    c = [-Q(1), w, 2*area*(i+j), -2*area*j*w]
    d = lcm(*(x.denominator for x in c))
    ints = [int(x*d) for x in c]
    g = gcd(*ints)
    for a in divisors(abs(ints[-1])//g):
        for b in divisors(abs(ints[0])//g):
            if gcd(a, b) != 1:
                continue
            x = Q(a, b)
            if 0 < x < w:
                y = i*area/(w-x)
                if x+y <= h and x*(x+2*y) == 2*j*area:
                    yield x, y


def descend(p):
    area = Q(3, p)
    boxes = {(m, m*area, Q(1)) for m in range(3, p//3+1)}
    todo = list(boxes)
    while todo:
        m, w, h = todo.pop()
        assert w*h == m*area
        for i in range(1, m):
            if 2 in (i, m-i) or i == 1:
                continue
            for u, v in ((w*i/m, h), (w, h*i/m)):
                b = (i, u, v)
                if b not in boxes:
                    todo.append(b)
                    boxes.add(b)
    return sorted(boxes)


def run():
    # The manuscript's nondegenerate positive control.
    control = [(w,x,y) for w,h in [(Q(49,54), Q(1)), (Q(1), Q(49,54))]
               for x,y in forks(w, h, Q(49,162), 1, 1)]
    assert control, control
    print('Positive control for full Y', control)
    tested = branches = possible = 0
    for p, count in [(11, 1), (13, 3), (17, 7)]:
        area = Q(3, p)
        boxes = descend(p)
        assert len(boxes) == count
        for m, a, b in boxes:
            tested += 1
            w, h = sorted((a, b))
            for i, j in product(range(1, m), repeat=2):
                if i+j < m:
                    for u, v in [(w,h), (h,w)]:
                        branches += 1
                        assert not list(forks(u, v, area, i, j))
            cuts = []
            for j in range(1, m//2+1):
                d = 2*j*area
                if d <= w*w:
                    assert not square(d)
                    continue
                t = (d+w*w)/(2*w)
                assert w < t <= (w+h)/2 and (m,j) in [(3,1), (4,2)]
                possible += 1
                cuts.append(j)
                # Two-piece child with long base L. Parallel splitting
                # would require this exact square. A triangular half is
                # excluded separately. A strip fixes its width and depth.
                L = h-t+w
                assert w*(2*L-w) == 4*area
                assert not square(L*L-2*area) and not square(2*area)
                strip = area/w
                assert w*(2*(L-strip)-w) == 2*area
                if m == 3:
                    assert L-strip == t
                else:
                    assert 2*t == w+h and 4*strip == h
            print('Prime',p,'weight',m,'spans',str(a),str(b),'diagonal weights',cuts)
    print(tested,'boxes,',branches,'oriented full-Y weight tests and',possible,'trapezoid splits checked.')


if __name__ == '__main__':
    run()
