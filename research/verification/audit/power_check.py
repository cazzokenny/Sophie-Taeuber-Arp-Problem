"""Exact divisor audit of the prime-power subcase of Study 15.
Uses the necessary alternatives in More67.Scale.powerReduction.
This calculation is outside the Lean kernel. Use Python 3.11+ without -O.
"""
from math import gcd,isqrt
from collections import Counter
if not __debug__:
    raise SystemExit('Assertions must be enabled')
P = 119989756886297
K = 1692338
D = 1477120
X = 6000000000000
Y = 35450885
weights = [254744,289779,716677,833152,1198076,1575863,1657303,1692338]
assert 48*K*D < P < 48*K*(D+1) and K < 2*D
assert Y == P//(2*K)+1 and 4210**2*2<Y and 4211**2*2>=Y
assert 17725437 == P**2//(4*K*P+96*K**2)+1
assert 17725437**2 == 314191116840969
assert (17725437**2+K-1)//K == 185655063
assert min(4*P*k*(X//k+1) for k in weights) == 2879754264695600474040784576

def divisors(n):
    return sorted({x for v in range(1,isqrt(n)+1) if n%v==0 for x in (v,n//v)})

def ordered(a,b,J,U,stats):
    # g*b - h*a = J. Do not assume the larger base is on either side.
    stats['ordered']+=1
    z = gcd(a,b)
    if J%z:
        return
    mod = a//z
    first = (J//z)*pow(b//z,-1,mod)%mod
    low,high = max(2,J//b+1),min(K-1,K*a//(2*U))
    start = low+(first-low)%mod
    for g in range(start,high+1,mod):
        stats['weights']+=1
        h,r = divmod(g*b-J,a)
        assert not r and 1<=h
        if h<g:
            stats['hits']+=1
            print('Survivor',a,b,J,U,g,h)

def audit(k):
    stats=Counter()
    for d in divisors(k):
        if d<4211:
            continue
        stats['d']+=1
        for w in divisors(d):
            if w>2015:
                continue
            # Fix the factor y with y*w=d. Write the other factor as x.
            # The labels A and B below follow the fixed and variable factors.
            y=d//w
            w2,y2=w*w,y*y
            # B*x <= 2*d. D*C*w² < d*x. Hence D*B*C < 2*y².
            bc=(2*y2-1)//D
            if not bc:
                continue
            stats['dw']+=1
            bound=min(4*w2,2*d*d//Y,bc)
            for B in range(1,bound+1):
                cmax=bc//B
                top=4*w2//B
                stats['pairs']+=top
                if gcd(B,w)>1 or gcd(y,w)>1:
                    continue
                # gcd(U,a,b)=1 and w² | |a-b| imply both A and B are units at w.
                # 96 | ABC follows from the equation since P is coprime to 96.
                need=96//gcd(96,B)
                if cmax<1 or (w%2==0 and cmax<32) or (w%3==0 and cmax<3):
                    continue
                for A in range(1,top+1):
                    if need//gcd(need,A)>cmax or gcd(A,w)>1:
                        continue
                    a=A*y2
                    # |x - sqrt(a/B)| < d/(D*B) < 2.
                    m=isqrt(a//B)
                    r=1 if d<=D*B else 2
                    lo=max(1,m-r+1,(Y+d-1)//d,(a+2*d-1)//(2*d))
                    hi=min(m+r,2*d//B,X//d)
                    for x in range(lo,hi+1):
                        if gcd(x,d)>1:
                            continue
                        b=B*x*x
                        c=abs(a-b)
                        U=d*x
                        if not c or c%w2 or P*c>=48*K*U:
                            continue
                        C=c//w2
                        if A*B*C%96 or gcd(U,gcd(a,b))!=1:
                            continue
                        J=P*(A*B*C//96)
                        if J>=2*K*U:
                            continue
                        assert U==x*y*w and U>=Y and a<=2*U and b<=2*U
                        assert D*C*w2<U and A*B<=4*w2 and gcd(y,w)==1
                        assert (x-m)**2<=4
                        print('Record',k,d,w,x,y,U,max(a,b),min(a,b),c,J)
                        ordered(a,b,J,U,stats)
                        ordered(b,a,J,U,stats)
    return stats

print('k  divisors  (d,w)  coefficient pairs  orders  weight visits  hits')
total=Counter()
keys=['d','dw','pairs','ordered','weights','hits']
for k in weights:
    result=audit(k)
    print(k,*(result[s] for s in keys),flush=True)
    total.update(result)
print('Total',*(total[s] for s in keys))
assert total['hits']==0
print('Prime-power subcase passed. The full six-trillion search is separate.')
