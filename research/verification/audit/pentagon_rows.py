"""Exact finite cross-check for Study 35, section 1. Python standard library."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt

def val(x,p):
    assert x>0
    i=0
    while x%p==0:
        i+=1
        x//=p
    return i,x

def frames(p,L):
    # Enumerate by the ordered base, then by the cut. Check the
    # determinant against five vertices in cyclic order.
    A=3*L**2//p
    for c in range(1,isqrt(2*A)+1):
        for b in range(c+1,min(2*L,(2*A+c*c)//(2*(c+1)))+1):
            h,res=divmod(2*A+c*c,2*b)
            if res or not c<h<=2*L:
                continue
            pts=[(0,0),(b,0),(b,h-c),(b-c,h),(0,h)]
            assert sum(x*v-u*y for (x,y),(u,v) in zip(pts,pts[1:]+pts[:1]))==2*A
            yield h,c,b

def check_banks():
    cases=0
    for n in range(1,9):
        for a in product('.LR',repeat=n):
            gaps=list(zip(a,a[1:]))
            if any((x=='R')+(y=='L')>1 or (x,y)==('L','R') for x,y in gaps):
                continue
            # Unmarked joint numbers can only come from quadrilaterals.
            cost=sum(x!='R' and y!='L' for x,y in gaps)
            joins=[i for i,(x,y) in enumerate(gaps) if x==y and x!='.']
            for bits in product([False,True], repeat=len(joins)):
                cut={i for i,v in zip(joins,bits) if v}
                rows=sum(t!='.' and (j==0 or j-1 in cut or a[j-1]=='.') for j,t in enumerate(a))
                assert rows<=1+(a[0]=='R')+cost+len(cut)
                cases+=1
    return cases

def check():
    cases=[(p,e,M,D) for p in [11,13,17,19,23,29,31,37,41,43]
           for e in (1,2) for M in (1,2,3,4)
           for D in (0,1,2) if D<=1 or (p<=19 and M<=2)]
    height=max(6*M*M*p**max(0,2*D-1) for p,e,M,D in cases)
    counts=[0]*(height+1)
    for j in range(1,height+1):
        for k in range(j,height+1,j):
            counts[k]+=1
    cache={}
    incidences=eligible=labels=paths=longest=multi=0
    cutoffs=0
    for p,e,M,D in cases:
        L=p**e*M
        if (p,L) not in cache:
            cache[p,L]=sorted(frames(p,L))
        A=Fraction(3*(p**D*M)**2,p)
        H=6*M*M*p**max(0,2*D-1)
        V=max(counts[:H+1])
        table={}
        blocks=defaultdict(set)
        legal=cache[p,L]
        incidences+=len(legal)
        for h,c,b in legal:
            if e-val(c,p)[0]>D:
                continue
            eligible+=1
            u=Fraction(c*p**D,2*p**e)
            assert u.denominator==1 and 0<2*u*u<A
            short=min(h,b)
            assert short<L<p*short
            r=val(short,p)[1]
            z=(A+2*u*u)*(p if D==0 else 1)
            assert z.denominator==1 and 1<=z<=H and z%r==0
            key=(int(u),r)
            word=(c,*sorted((h,b)))
            assert table.setdefault(key,word)==word
            blocks[int(u)].add(word)
        assert all(len(block)<=V for block in blocks.values())
        assert len(table)<=isqrt(int(A/2))*V
        labels+=len(table)
        # Acyclic graph on every possible height drop. Use every cut,
        # including those of too great a depth, on the connecting path.
        for m in {1,2,3,4,7,13,29,1+isqrt(int(A/2))}:
            dp=defaultdict(int)
            length=defaultdict(int)
            for h,c,b in legal:
                cost=int(c*p**D>=2*m*p**e)
                dp[h]=max(dp[h],cost+dp[h-c])
                length[h]=max(length[h],1+length[h-c])
            w=max(dp.values(),default=0)
            longest=max(longest,max(length.values(),default=0))
            assert w<=int(A/(4*m*m)+Fraction(1,2))
            multi+=int(w>=2)
            paths+=1
        # Independent integer optimization of the two bounds and comparison
        # to the strengthened cubic inequality.
        n=isqrt(int(A/2))
        for K in (0,1,2,3,12,25,100):
            J=min([n*V]+[(m-1)*V+K*int(A/(4*m*m)+Fraction(1,2)) for m in range(1,n+1)])
            assert J**3<=4*V*V*K*A
            cutoffs+=1
    print('Parameter cases',len(cases),'depths 0, 1, 2, largest divisor range',height)
    print('Oriented incidences over depth tests',incidences,'eligible',eligible,'distinct labels',labels)
    print('Threshold tests',paths,'with multiple large cuts',multi,'longest admissible path',longest)
    print('Optimized cubic tests',cutoffs,'bank and interruption patterns',check_banks())
    print('The finite tests use local polygons and resolved incidences. They do not enumerate tilings.')

if __name__=='__main__':
    check()
