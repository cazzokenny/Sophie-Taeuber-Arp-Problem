"""Recalculate ranks by exact matrix reduction on rational support spaces."""
from collections import Counter
from random import Random
from sympy import Matrix, Rational as Q, eye, zeros

def partitions(n):
    # Restricted growth strings choose the first occurrence as reference.
    if n==1:
        yield (0,)
    else:
        for g in partitions(n-1):
            for i in range(max(g)+2):
                yield g+(i,)

def main():
    R=Random(3902)
    counts=Counter()
    for n in range(2,6):
        for family in range(5):
            # Construct W,Z with symmetric part of W^t Z equal to 3 l l^t.
            x=Matrix([1 if family in (0,4) else 1+i%2 if family==1 else Q(3+i,2) for i in range(n)])
            y=Matrix([3/(n*a) for a in x])
            L=y/3 if family<3 else eye(n).col(0)/x[0]
            d=y-3*L
            P=eye(n)-x*x.T/(x.dot(x))
            A=zeros(n) if family<2 else Matrix(n,n,lambda i,j:R.randint(-3,3))
            M=(d*x.T-x*d.T)/(x.dot(x))+P*(A-A.T)*P
            W=eye(n)
            Z=3*L*L.T+M
            assert Z*x==y and L.dot(x)==1 and W.T*Z+Z.T*W==6*L*L.T
            assert (W+Z).det()!=0
            for g in partitions(n):
                refs=[g.index(t) for t in g]
                b=n-len(set(g))
                if not b: continue
                H=Matrix.vstack(*(eye(n).row(i)-eye(n).row(j) for i,j in enumerate(refs) if i!=j))
                F=(H*W).col_join(H*Z)
                r=F.rank()
                assert r>=b and (H*(W+Z)).rank()==b
                same=all((x[i],y[i])==(x[j],y[j]) for i,j in enumerate(refs))
                if r==b: assert same
                if not same: assert r>=b+1
                # Padding by one arbitrary column corresponds to an extra free run coordinate.
                Q1=Matrix(2*b,1,lambda i,j:R.randint(-1,1))
                assert F.row_join(Q1).rank()>=r
                counts[('equal rank' if r==b else 'strict',same)]+=1
    assert len(counts)==3
    for (t,s),n in sorted(counts.items()):
        print(t,'all within-group factors identical',s,'instances',n)
    print('PASS. Exact support matrix instances',sum(counts.values()))
    print('These test the linear algebra only. They need not be geometrically realizable tilings.')
if __name__=='__main__':
    main()
