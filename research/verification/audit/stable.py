"""Exact rational test families for Study 25.01. Standard library only."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import isqrt

def move(g,v):
    (a,b,c),sgn=g
    u,w,d=v
    t=(u/6+w/2,u/6-w/2,-u/3)
    return t[a]+t[b]-2*t[c], t[a]-t[b], sgn*d

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def dot(a,b):
    return a[0]*b[0]+3*a[1]*b[1]+3*a[2]*b[2]

def basis(n,j):
    return [Q(i==j) for i in range(n)]

G=list(product(permutations(range(3)),(-1,1)))
E=[basis(3,i) for i in range(3)]
mat=lambda g:tuple(move(g,e) for e in E)
S={mat(g) for g in G}
assert len(S)==12
for g in G:
    for a,b in product(E,repeat=2):
        assert dot(move(g,a),move(g,b))==dot(a,b)
    for h in G:
        assert tuple(move(g,move(h,e)) for e in E) in S

# A different symmetry for each column could create an erroneous match.
a,b,c=map(tuple,E)
a1=next(move(g,a) for g in G if move(g,a)!=a)
assert any(move(g,a)==a1 for g in G)
assert not any(move(g,a)==a1 and move(g,b)==b for g in G)

def study(k,tail,twist):
    n=k+tail
    assert isqrt(k)**2==k and (not twist or (k==4 and tail>0))
    I=range(n)
    r=[Q(t,2) if twist else Q(0) for t in (1,1,-1,-1)]+[Q(0)]*n
    def evaluate(x):
        avg=sum(x[:k])/k
        diff=sum(a*b for a,b in zip(x,r))
        # The first block uses a zero-mean projection. For the twisted
        # variant, rotate part of one mode into the next output.
        A=[(x[i]-avg-r[i]*diff/2,Q(0),Q(0)) for i in range(k)]
        y=avg*isqrt(k)
        for i in range(k,n):
            A.append((y,diff/2 if i==k else Q(0),Q(0)))
            y=x[i]
        return [move(G[(5*i+3)%12],v) for i,v in enumerate(A)],y
    B=[basis(n,i) for i in I]
    L=[evaluate(x) for x in B]
    for i,j in product(I,repeat=2):
        A,bx=L[i]; C,by=L[j]
        assert sum(map(dot,A,C))+bx*by==int(i==j)
    # The solution has first k entries one, then sqrt(k+1), sqrt(k+2), ...
    sq=[1]*k+list(range(k+1,n+1))
    unit,_=evaluate([Q(1)]*k+[Q(0)]*tail)
    for i in I:
        if i<=k:
            assert sq[i]-dot(unit[i],unit[i])==1
        else:
            assert sq[i]-sq[i-1]*dot(L[i-1][0][i],L[i-1][0][i])==1
    blocks=[tuple(I)]
    rounds=0
    while True:
        columns=[evaluate([Q(i in B) for i in I])[0] for B in blocks]
        def signature(i,g):
            return tuple(move(g,col[i]) for col in columns)
        new=[]
        for block in blocks:
            classes={}
            for i in block:
                orbit=min(signature(i,g) for g in G)
                classes.setdefault(orbit,[]).append(i)
            new.extend(tuple(C) for C in classes.values())
        if new==blocks:
            break
        blocks=new
        rounds+=1
        assert rounds<n
    assert blocks==[tuple(range(k))]+[(i,) for i in range(k,n)]
    assert rounds==(tail if k==1 or tail<2 else tail-1), (k,tail,rounds)
    # Use the known local coordinate frame to align the data. Recover the
    # complete matrix by polarization. It must be the PSD outer product.
    inv=[next(g for g in G if [move(g,move(G[(5*i+3)%12],e)) for e in E]==list(map(tuple,E))) for i in I]
    def matrix(x):
        A,_=evaluate(x)
        return [move(g,z) for g,z in zip(inv,A)]
    A=list(map(matrix,B))
    edges=[(i,j,Q(1,len(C))) for C in blocks for i,j in combinations(C,2)]
    for u,v in product(I,repeat=2):
        y=sum(w*((B[u][i]-B[u][j])*(B[v][i]-B[v][j])-
            dot(sub(A[u][i],A[u][j]),sub(A[v][i],A[v][j]))) for i,j,w in edges)
        assert y==Q(3,4)*r[u]*r[v]
    return rounds,len(edges)

cases=[(1,t,False) for t in (0,1,3,7,12)]+[(k,t,False) for k in (4,9,16) for t in (0,1,4)]
cases+=[(4,t,True) for t in (1,3,6)]
tests=[study(*args) for args in cases]
print("Study 25.01: 12 exact isometries, 144 compositions, single-symmetry negative test")
print(len(cases),"models,",sum(b for _,b in tests),"positive pairs. Energy and certificate matrices checked entry by entry.")
print("Longest strict refinement:",max(a for a,_ in tests),"rounds. Includes nonzero rank-one forms.")
