"""Finite rational exclusion on the 81 sign cases. Independent of Lean execution."""
from ring_base import *
from ring_resultant import plan,prep,transform,quad,rows,cross
from ring_roots import Q,positive,roots2
from collections import Counter
from math import gcd, lcm
import sys, csv, io

CANDIDATES=[]

def solve(name,mask,forms,lines,k,W,H,stats,control=None):
    i,*other=W
    R=[r[:5]+(r[5]-24*k*H*H*j,) for j,r in zip(other,rows(forms,int(name[0]=='T'),k,i,H))]
    # rows uses //2 on the constant quadratic coefficients, always integral.
    assert all((x*H.denominator**4)%1==0 for r in R for x in r)
    R=[tuple(int(x*H.denominator**4) for x in r) for r in R]
    L,_=transform(R,plan(R))
    L=[l for l in L if any(l)]
    if not L:
        stats['lost']+=1
        return 'lost'
    if len(L)==2:
        x,y,z=cross(*L)
        if z:
            if any(quad(q,(x,y,z)) for q in R):return
            pts=[(Q(x,z),Q(y,z))]
        elif x or y:return
        else:pts=None
    else:pts=None
    if pts is None:
        u,v,w=L[0]
        if not u and not v:return
        def sub(t):
            return (v*t,-(u*t+w),v) if v else (-w,u*t,u)
        def line(r):
            x=quad(r,sub(0))
            y=quad(r,sub(1))
            z=quad(r,sub(-1))
            return (y+z-2*x,y-z,2*x)
        q=next((q for q in map(line,R) if any(q)),None)
        if not q:
            stats['line']+=1
            return 'line'
        pts=[]
        for t in roots2(q):
            x,y,z=sub(t)
            if all(quad(r,(x,y,z))==0 for r in R):pts.append((x/z,y/z))
    if control is not None:
        return any((a/(2*k*H),b/(2*k*H))==control for a,b in pts)
    for a,b in pts:
        stats['rational']+=1
        s=2*k*H
        c=a+6*i-(name[0]=='T')*k*H*H
        d=b+2*k*H*H
        X=(s,a,b,c,d)
        assert all(k*val(q,X)==6*w*s*s for w,q in zip(W,forms))
        u=c+(d-b)*(name[0]=='T')
        in_range=a<c and b<d and -s<a and u<s and -s<b and d<s and -s<a+b and c+d<s
        actual=''.join(str(int(f(dict(zip('sabcd',X)))<0)) for f in lines)
        CANDIDATES.append([name,mask,k,*W,H,a/s,b/s,c/s,d/s,int(in_range),actual])
        if not in_range:continue
        stats['inside']+=1
        if mask==actual:
            raise AssertionError((name,mask,k,W,X))
def group(n,k,grid=False):
    stats=Counter()
    bad=[]
    for name,mask,forms,lines in catalogue():
        if name!=n:continue
        last=0
        for W in weights(k):
            if last!=W[0]:
                last=W[0]
                calc,pl,bits=prep(forms,int(name[0]=='T'),k,last,grid)
            stats['cases']+=1
            c=calc(W[1:4])
            if not c:
                stats['zero']+=1
                bad.append(('zero',name,mask,k,W))
                continue
            for H in positive(c):
                stats['heights']+=1
                e=solve(name,mask,forms,lines,k,W,H,stats)
                if e:bad.append((e,name,mask,k,W,str(H)))
    return stats,bad
def controls():
    # For every sign case construct an integral example with its OWN
    # weights, and require the projection and back substitution to recover it.
    count=0
    for name,mask,forms,lines in catalogue():
        delta=int(name[0]=='T')
        def choices():
            for s in range(3,13):
                for a,c in combinations(range(1-s,s),2):
                    for b,d in combinations(range(1-s,s),2):
                        u=c+delta*(d-b)
                        if not (-s<a+b and u<s and c+d<s):continue
                        X=(s,a,b,c,d)
                        if ''.join(str(int(f(dict(zip('sabcd',X)))<0)) for f in lines)!=mask:continue
                        yield X
        for s,a,b,c,d in choices():
            areas=[val(q,(s,a,b,c,d)) for q in forms]
            assert min(areas)>0
            W=tuple(j//gcd(*areas) for j in areas)
            k=sum(W)
            H=Q(d-b,s)
            calc,_,_=prep(forms,delta,k,W[0],True)
            poly=calc(W[1:4])
            if not poly:continue
            assert H in set(positive(poly))
            ok=solve(name,mask,forms,lines,k,W,H,Counter(),control=(Q(a,s),Q(b,s)))
            if ok is True:break
            assert ok in ('lost','line')
        else:raise AssertionError(('no positive control',name,mask))
        count+=1
    assert count==81
    print('Positive controls recovered in all 81 sign cases.',flush=True)

def lean_candidates():
    # The coordinates in the Lean table are cleared by one common denominator.
    text=(src/'Ring65Recheck.lean').read_text()
    table=text.split('def candidates : List Candidate :=',1)[1].split('theorem candidateCount',1)[0]
    found=[]
    for label,flags,values in re.findall(r'⟨([PT][1-5]),⟨([a-z,]+)⟩,([0-9,-]+)⟩',table):
        mask=''.join({'true':'1','false':'0'}[t] for t in flags.split(','))
        found.append([label,mask,*map(int,values.split(','))])
    expect=[]
    for row in CANDIDATES:
        a,b,c,d=row[9:13]
        den=lcm(*(r.denominator for r in (a,b,c,d)))
        expect.append([*row[:3],den,*[int(r*den) for r in (a,b,c,d)]])
    assert expect==found
    print('All 21 records match the Lean candidate literals.')
def main():
    controls()
    summary=Counter()
    for k in (10,11,13,17):
        counts=Counter()
        for n in names:
            stats,bad=group(n,k,'--grid' in sys.argv)
            assert not bad,bad[:3]
            counts.update(stats)
        assert counts['cases']==81*comb(k-1,4)
        print('k =',k,'systems, heights, back substitutions, in range:',
              *(counts[key] for key in ('cases','heights','rational','inside')),flush=True)
        summary.update(counts)
    assert summary==Counter(cases=214731,heights=1060,rational=21,inside=4),summary
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow('layout assumed k center bottom right top left height a b c d inside actual'.split())
    writer.writerows(CANDIDATES)
    path=Path(__file__).with_name('ring_candidates.csv')
    lean_candidates()
    assert path.read_text()==out.getvalue()
    if '--grid' in sys.argv:print('21 point interpolation check passed on every projection.')
    print('No sign-consistent solution in the required geometry. No rank loss, zero polynomial or unexamined line.')
if __name__=='__main__':main()
