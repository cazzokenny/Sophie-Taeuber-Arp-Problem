"""Exact regression for the ten-piece path, independent of the local proof.

Use integer coordinates in the hexagon of side s. Build all fragments
(a,b) -> (c,b) with their two outer weights, without orienting b+c.
A second fragment reflected by (x,y) -> (-y,-x) supplies the other end.
The two fragments agree exactly when their middle points match.
"""
from collections import Counter, defaultdict

def fragments(s,k):
    area=6*s*s
    def weight(t):
        u,r=divmod(k*t,area)
        return u if r==0 and 0<u<k else 0
    out=defaultdict(list)
    for b in range(1-s,s):
        stop=min(s,s-b)
        for a in range(max(1-s,1-s-b),stop-1):
            # Tip area by subtracting the two truncated corners.
            x,y=a+s,a+b+s
            i=weight(2*x*y-(x-s if x>s else 0)**2-(y-s if y>s else 0)**2)
            if not i:continue
            z=2*(s-a)*(s+b)-(a*a if a<0 else 0)
            for c in range(a+1,stop):
                j=weight(z-(s-c)**2+((b+c)**2 if b+c<0 else 0))
                if j:out[c,b].append((a,i,j))
    return out

def joined(s,k):
    parts=fragments(s,k)
    count=Counter()
    witness=None
    for (c,b),left in parts.items():
        count['fragments']+=len(left)
        for a,i,j in left:
            for t,r,h in parts.get((-b,-c),()):
                d=-t
                assert a<c and b<d and max(map(abs,(a,b,c,d,a+b,c+b,c+d)))<s
                rest=k-i-j-h-r
                assert rest>0
                if b+c>=0:
                    C,D=s-c,s-d
                    assert 1<=C and 1<=D and s<C+D<2*s and 2*r<k
                    assert k*(C*C+2*(s-b)*C+D*D-s*s)==(h+r)*6*s*s
                count['paths']+=1
                if witness is None:witness=(a,b,c,d,i,j,h,r,rest)
    return count,witness

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    stats=Counter()
    for s in range(1,241):
        counts,w=joined(s,10)
        assert w is None
        stats.update(counts)
    print('Ten-tile grid from side 1 through 240,',stats['fragments'],'two-weight fragments,',stats['paths'],'four-weight paths.')
    assert stats['fragments']>0
    assert stats==Counter(fragments=116)
    counts,w=joined(2,24)
    assert counts==Counter(fragments=5,paths=2)
    assert w==(0,-1,1,0,4,3,3,4,10)
    print('Positive control at side 2 and total weight 24, two paths, one witness',w)
