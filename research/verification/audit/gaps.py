"""Check the layer identity by listing bases, without running a greedy algorithm."""
from itertools import combinations
from random import Random
from collections import Counter
p=11

def rank(A,S):
    rows=[[a[j]%p for j in S] for a in A]
    k=0
    for j in range(len(S)):
        i=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if i is None: continue
        rows[k],rows[i]=rows[i],rows[k]
        w=pow(rows[k][j],-1,p)
        for i in range(k+1,len(rows)):
            c=w*rows[i][j]%p
            rows[i]=[(x-c*y)%p for x,y in zip(rows[i],rows[k])]
        k+=1
    return k

def audit(A,m,frame):
    n=len(m)
    r=len(A)
    U=list(range(2*n))
    ev=m+[-1-a for a in m]
    weights=[sum(ev[j] for j in J) for J in combinations(U,r) if rank(A,J)==r]
    actual=max(weights)-min(weights)
    def link(J):
        return rank(A,J)+rank(A,[j for j in U if j not in J])-r
    def gap(h):
        J=[j for j in U if ev[j]>=h]
        return link(J)
    levels=sorted(set(ev))
    calc=sum((b-a)*gap(b) for a,b in zip(levels,levels[1:]))
    assert calc==actual
    cuts=sorted(set(m))
    omitted=0
    jumps=[]
    for a,b in zip(cuts,cuts[1:]):
        u,v=gap(b),gap(-1-a)
        jumps.append(b-a)
        if frame: assert u==v and u>=1
        omitted+=int(u+v==0)
    if frame:
        assert actual>=2*(max(m)-min(m))
    else:
        assert omitted<=n-r-1
        assert sum(sorted(jumps,reverse=True)[n-r-1:])<=actual
    return actual

def main():
    R=Random(3903)
    count=Counter()
    for n in range(2,6):
        a=[1-n]+[1]*(n-1)
        for _ in range(12):
            # Graph y=Kx, diag(a)K skew with row sums a. The all-ones
            # vector belongs to the graph. Randomize its lower right block.
            B=[[0]*n for i in range(n)]
            for i,j in combinations(range(1,n),2):
                B[i][j]=R.randrange(p)
                B[j][i]=-B[i][j]
            for i in range(1,n):
                B[i][0]=1-sum(B[i])
                B[0][i]=-B[i][0]
            K=[[(z*pow(a[i],-1,p))%p for z in row] for i,row in enumerate(B)]
            assert all(sum(row)%p==1 for row in K)
            T=[[int(i==j) for j in range(n)]+[K[j][i] for j in range(n)] for i in range(n)]
            m=[R.randrange(6) for _ in range(n)]
            audit(T,m,True)
            count['frame']+=1
        for nblocks in range(1,n+1):
            # Each block is the row span of (e_i-e_first,0). This
            # isotropic example has one independent split per block.
            blocks=[[] for _ in range(nblocks)]
            for i in range(n):blocks[i%nblocks].append(i)
            A=[[int(j==i)-int(j==g[0]) for j in range(n)]+[0]*n
               for g in blocks for i in g[1:]]
            for _ in range(10):
                m=[R.randrange(9) for _ in range(n)]
                audit(A,m,False)
                count['scattered']+=1
    print('PASS. All bases listed at p = 11.',dict(count))
    print('The examples are reduced spaces only. They do not test the lift or the minor bound.')
if __name__=='__main__':main()
