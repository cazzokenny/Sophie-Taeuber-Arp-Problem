"""Exact rational roots by lifting simple modular roots and checking in Z."""
from math import gcd, isqrt
from fractions import Fraction as Q
def norm(c):
    while c and c[-1]==0:c.pop()
    if not c:return []
    g=gcd(*c)
    if c[-1]<0:g=-g
    return [x//g for x in c]
def squarefree(c):
    # Primitive integer pseudo-remainders compute a gcd over Q.
    a=c
    b=norm([j*x for j,x in enumerate(c) if j])
    while b:
        t=a
        while len(t)>=len(b):
            n=len(t)-len(b)
            t=norm([x*b[-1] for x in t[:n]]+[x*b[-1]-t[-1]*y for x,y in zip(t[n:],b)])
        a,b=b,t
        if len(a)==1:return c
    v=c.copy()
    q=[]
    while len(v)>=len(a):
        k,r=divmod(v[-1],a[-1])
        assert r==0
        q.append(k)
        for i,x in enumerate(reversed(a)):v[-1-i]-=k*x
        assert v.pop()==0
    assert not any(v)
    return norm(q[::-1])
def test(c,p):
    c=[x%p for x in reversed(c)]
    roots=[]
    for i in range(p):
        t=c[0]
        for x in c[1:]:t=t*i+x
        if t%p==0:roots.append(i)
    for i in roots:
        t=c[0]
        d=0
        for x in c[1:]:d=d*i+t;t=t*i+x
        if d%p==0:return None
    return roots
def primes():
    n=5
    while True:
        if all(n%j for j in range(3,isqrt(n)+1,2)):yield n
        n+=2
def horner(c,x):
    t=c[-1];d=0
    for y in c[-2::-1]:d=d*x+t;t=t*x+y
    return t,d
def check(c,x,y):
    t=c[-1];v=y
    for a in c[-2::-1]:t=t*x+a*v;v*=y
    return t==0
def positive(c):
    # 0 < H < 2. Rational root theorem gives H = N / lc.
    assert c and c[-1] and c[0]
    if all(t>=0 for t in c) or all(t<=0 for t in c):return
    if c[-1]<0:c=[-x for x in c]
    for p in primes():
        if p==19:
            c=squarefree(c)
        if c[-1]%p==0:continue
        rr=test(c,p)
        if rr is not None:break
    lead=c[-1]
    for x in rr:
        m=p
        while m<2*lead:
            t,d=horner(c,x)
            m*=m
            x=(x-t*pow(d,-1,m))%m
        n=(lead*x)%m
        if 0<n<2*lead and check(c,n,lead):
            yield Q(n,lead)

def roots2(q):
    a,b,c=q
    if a==0:
        if b:yield Q(-c,b)
        else:assert c
        return
    d=b*b-4*a*c
    if d<0:return
    u=isqrt(d)
    if u*u==d:
        yield Q(-b+u,2*a)
        if u:yield Q(-b-u,2*a)
