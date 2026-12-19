"""Second calculation for Study 12 C. Requires SymPy. No Lean output is read."""
from fractions import Fraction as Q
from collections import Counter
from math import prod, isqrt
from sympy import Poly, symbols, QQ

X = symbols("X")

def roots(F, offset):
    # Exploit reversal only as a polynomial identity, checked coefficient by coefficient.
    # Do not assume a solution has reflection symmetry.
    P=F.shift(offset)
    parity=P.degree()%2
    assert all(deg[0]%2==parity for deg,c in P.terms())
    G=Poly.from_dict({(deg[0]//2,):c for deg,c in P.terms()},X,domain=QQ)
    if parity or G.eval(0)==0:
        yield offset
    for y in G.ground_roots():
        if y<=0:
            continue
        z=Q(isqrt(int(y.p)),isqrt(int(y.q)))
        if z*z==y:
            yield offset+z
            yield offset-z

def sequences(n, a, b, rim):
    # In the rim-deleted case the two end values relative to the hub are unknown.
    # The interior equations determine their ratio, and the hub determines X.
    d = 1 + Q(b, a)
    count = n-1 if rim else n
    R = [Poly(X + j*d, X, domain=QQ) for j in range(count)]
    P, D = prod(R), prod(r-1 for r in R)
    equation = (R[-1]+1)*D + (Poly(2-X, X, domain=QQ))*P if rim else P-D
    F = Poly(equation, X, domain=QQ)
    assert F.degree() == n-1
    for t in roots(F,(1-(count-1)*d)/2):
        assert F.eval(t)==0
        r = [t + j*d for j in range(count)]
        if any(x in (0,1) for x in r):
            continue
        y = [Q(1)]
        for v in r:
            y.append(y[-1]*v/(v-1))
        if rim:
            if y[-1] == y[0]:
                continue
            y = [v/(y[-1]-y[0]) for v in y]
            assert sum(1/v for v in y) == 0 and y[-1]-y[0] == 1
        else:
            assert y[-1] == y[0] == 1
        # Substitute into each original balance, including signs.
        for i in range(1,count):
            assert a/(y[i]-y[i-1])+b/y[i]+a/(y[i]-y[i+1]) == 0
        yield y

def drops(y, rim):
    return Counter(abs(x) for x in (y if rim else y[1:-1]) + [a-b for a,b in zip(y,y[1:])])

def main():
    tests = Counter()
    for n in range(3,35):
        for a,b in [(1,1),(3,5),(35,3),(Q(10,3),Q(6,7)),(Q(7,12),Q(5,4))]:
            sol = list(sequences(n,a,b,False))
            assert len(sol) == int(n%2==0)
            tests["spoke"] += 1
            if sol:
                assert sol[0] == sol[0][::-1]
                assert all(0<v<1 for v in sol[0][1:-1])
            if a != 1:
                continue
            dual = list(sequences(n,a,b,True))
            assert len(dual) == len(sol)
            tests["rim"] += 1
            if not dual:
                continue
            assert dual[0] == [-v for v in reversed(dual[0])]
            s = drops(sol[0],False)
            r = drops(dual[0],True)
            assert len(s) == len(r) == n
            assert sorted(s.values()) == sorted(r.values()) == [1]+[2]*(n-1)
            assert Counter({1/((2*n-1)*x):k for x,k in s.items()}) == r
            tests["paired"] += 1
    print("PASS. All rational roots, orders 3 through 34.",dict(tests))
    print("Finite check via the original balance equations. The rim polynomial uses the hub directly.")
if __name__=="__main__":
    main()
