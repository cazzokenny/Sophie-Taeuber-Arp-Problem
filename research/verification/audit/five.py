"""Independent exact arithmetic on the Lean literals. No discovery code, CAS or Lean imports."""
import re
from ast import literal_eval as read
from collections import Counter
from itertools import zip_longest
from pathlib import Path
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions required")
src = Path(__file__).resolve().parents[1] / "src" / "Plus"
names = 'abcde'
pairs = [(i,j) for j in range(5) for i in range(j)]
def labels(s):
    return [(names.index(a), names.index(b), int(d)) for d,a,b in re.findall(r': R (\d) (\w) (\w)\)',s)]
cases = {int(n):labels(l) for n,l in re.findall(r'\| end(\d+) (.*)', (src/'FiveCases.lean').read_text())}
assert sorted(cases) == list(range(1,75))
def evaluate(c,x):
    return sum(a * x**i for i,a in enumerate(c))
def lower(c):
    return (c[0] - sum(abs(t) for t in c[1:])) if c else 0
def add(*cs):
    return [sum(x) for x in zip_longest(*cs,fillvalue=0)]
def neg(c):
    return [-x for x in c]
def one(s,pattern):
    a, = re.findall(pattern,s)
    return a

def audit(n,B,H,W,P=None,Q=None):
    assert B>0 and len(H)==5 and len(W)==10
    assert all(lower(w)>=0 for w in W)
    assert [e[:2] for e in cases[n]]==pairs
    assert all(0<=e[2]<6 for e in cases[n])
    rem = [[add(t[r-1],t[(r+1)%6],neg(t[r])) for r in range(6)] for t in H]
    for (i,j,d),w in zip(cases[n],W):
        for k,r in [(i,d),(j,(d+3)%6)]:
            rem[k][r] = add(rem[k][r],neg(w))
    assert all(lower(c)>=0 for l in rem for c in l)
    assert not any(add([-6*B],*(c for l in rem for c in l)))
    for j,t in enumerate(H):
        assert len(t)==6 and lower(add(*t))>=1
        # Evaluate at D+1 different integers to prove a polynomial identity
        # of degree at most D. The box expression uses widths and two cuts.
        D = max(0,2*(max(map(len,t))-1),len(P)+len(Q[j])-2 if P else 0)
        for x in range(-(D//2),D-D//2+1):
            b,f,d,na,ne,nc = (evaluate(c,x) for c in t)
            area = 2*(b+na)*(d+nc) - (na+nc-ne)**2 - (b+d-f)**2
            assert 5*area-6*B**2 == (evaluate(P,x)*evaluate(Q[j],x) if P else 0)
            counts['evaluations']+=1
        counts['identities']+=1

counts=Counter()
degrees=Counter()
done=set()
for file in sorted(src.glob("FiveProof*.lean")):
    for key,s in re.findall(r'namespace C(\d+)\n(.*?)end C\1\n',file.read_text(),re.S):
        n=int(key)
        assert n not in done and labels(one(s,r'theorem exclude (.*)'))==cases[n]
        done.add(n)
        B=int(one(s,r'def B : Int := (\d+)'))
        def data(k):
            return read(one(s,r'def '+k+r' : Co := (.*)'))
        H=[read('['+one(s,rf'def H{j} : Six Co := ⟨(.*)⟩')+']') for j in range(5)]
        Q=[data('Q'+str(j)) for j in range(5)]
        P=data('P')
        W=[data('W'+str(j)) for j in range(10)]
        assert evaluate(P,0)*evaluate(P,1)<0
        mod=int(one(s,r'Avoid P (\d+)'))
        assert mod>1 and all(gcd(j,mod)==1 for j in range(1,mod))
        # Test the affine line plus the point at infinity independently.
        assert P[-1]%mod and all(evaluate(P,j)%mod for j in range(mod))
        j,al,be=map(int,one(s,r'same \(per H(\d)\) \[(-?\d+),(-?\d+)\]'))
        assert be>0 and not any(add(*H[j],[-al,-be]))
        audit(n,B,H,W,P,Q)
        degrees[len(P)-1]+=1
assert done==set(cases)-{35}
R=[[-448,0,1120,1120,1120,672],[576,-223,225,448,1120,1120],
   [1120,1120,448,-576,544,1120],[576,1024,448,448,223,799],[672,1120,1120,1120,0,-448]]
audit(35,1120,[[[x] for x in r] for r in R],[[w] for w in (897,0,321,223,1024,1247,672,0,96,1024)])
T=[list(map(int,l.split())) for l in re.findall(r'tangent g\.\w+ ([0-9 ]+) \(by', (src/'FiveEqual.lean').read_text())]
assert T==[[h[i-1]+h[(i+1)%6]-h[i] for i in range(6)]+[1344000000] for h in R]
assert [R[0][i] for i in [2,1,0,5,4,3]] != R[4]  # translation also needed
a,b=[R[0][i] for i in [2,1,0,5,4,3]],R[4]
x,y=b[0]-a[0],b[2]-a[2]
assert [v-u for u,v in zip(a,b)]==[x,x+y,y,-x,-x-y,-y]
print("Checked 74 separation words against the actual Lean source.")
print("73 irrational obstructions, by degree",dict(sorted(degrees.items())))
print("Case 35: exact tangent rows and a reflected pair up to translation.")
print(counts['identities'],"area identities verified at",counts['evaluations'],"integer evaluation points in total.")
print("All residual weights, exterior totals, perimeter floors, selected affine terms and projective tests pass.")
