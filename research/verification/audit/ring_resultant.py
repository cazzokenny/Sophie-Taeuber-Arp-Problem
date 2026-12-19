"""Exact projection of one weighted sign case onto the normalized height.

Substitute s = 2 k H, d = b + 2 k H^2, c = a + 6 i - delta k H^2.
Then H is the height divided by the original side, in (0,2).
The center equation holds identically. Three other equations remain.
"""
from ring_base import val
from itertools import combinations
from math import gcd

def rows(forms,delta,k,i,H):
    S=2*k*H
    x=6*i-delta*k*H*H
    y=2*k*H*H
    def line(q):
        def f(a,b):return val(q,(S,a,b,a+x,b+y))
        r=f(0,0)
        p=f(1,0)-r
        t=f(0,1)-r
        a=f(-1,0)-r+p
        assert a%2==0
        a=a//2
        b=f(1,1)-r-p-t
        c=f(0,-1)-r+t
        assert c%2==0
        c=c//2
        return a,b,c,p-a,t-c,r
    assert line(forms[0])==(0,0,0,0,0,24*k*i*H*H)
    return tuple(line(q) for q in forms[1:4])

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(x,y):
    a,b,c=x
    d,e,f=y
    return b*f-c*e,c*d-a*f,a*e-b*d
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def times(a,x):
    return tuple(a*b for b in x)
def quad(row,v):
    a,b,c,d,e,f=row
    x,y,z=v
    return a*x*x+b*x*y+c*y*y+(d*x+e*y+f*z)*z
def restrict(row,L):
    # L^t adj(2 Q) L, where Q is the symmetric conic matrix.
    a,b,c,d,e,f=row
    return quad((4*c*f-e*e,2*(d*e-2*b*f),4*a*f-d*d,
                 2*(b*e-2*c*d),2*(b*d-2*a*e),4*a*c-b*b),L)
def plan(R):
    # Row-reduce the three leading binary quadratic forms once.
    M=[list(r[:3])+[int(i==j) for j in range(3)] for i,r in enumerate(R)]
    n=0
    for j in range(3):
        ind=next((i for i in range(n,3) if M[i][j]),None)
        if ind is None:continue
        M[n],M[ind]=M[ind],M[n]
        for i in range(3):
            if i==n or M[i][j]==0:continue
            V=[M[n][j]*x-M[i][j]*y for x,y in zip(M[i],M[n])]
            M[i]=[x//gcd(*V) for x in V]
        n+=1
    assert n in (1,2,3)
    if n==3:
        assert all(M[i][i]!=0 for i in range(3))
        # P_j evaluates to D times a^2, ab, b^2 respectively.
        D=M[0][0]*M[1][1]*M[2][2]
        U=[times(-D//m[i],m[3:]) for i,m in enumerate(M)]
    else:
        D=1
        U=[m[3:] for m in M]
    return n,D,U
def transform(R,pl):
    n,D,U=pl[:3]
    L=[[dot(v,w) for w in zip(*(r[3:] for r in R))] for v in U]
    if n==3:
        # a P_1 - b P_0 and a P_2 - b P_1 both vanish.
        # Multiply by D and use P again to remove the quadratic terms.
        def rel(p,q):
            return tuple(q[0]*L[0][i]+(q[1]-p[0])*L[1][i]-p[1]*L[2][i]+v
                         for i,v in enumerate((D*q[2],-D*p[2],0)))
        return [rel(L[0],L[1]),rel(L[1],L[2])],R
    Q=[tuple(dot(v,w) for w in zip(*R)) for v in U[:n]]
    return L[n:],Q
def project(R,pl):
    L,Q=transform(R,pl)
    if len(L)==2:
        # At a common solution their cross product is either zero or
        # proportional to (a,b,1). Every conic vanishes on this vector.
        u=cross(*L)
        return [quad(q,u) for q in Q]
    if pl[3]:
        # Both conics have the same fixed point on the line at infinity.
        # The coefficient of a^2 after substitution is identically zero,
        # certified by interpolation in prep. Eliminate a between two lines.
        u,v,w=L[0]
        def linear(q):
            a,b,c,d,e,f=q
            return -b*w*v+2*c*u*w+d*v*v-e*u*v,c*w*w-e*w*v+f*v*v
        x,y=linear(Q[0])
        z,t=linear(Q[1])
        return [x*t-y*z]
    # If L is zero, the following three values vanish. Otherwise
    # restricting a pencil of two conics to L gives two binary quadratics
    # with a common projective zero. The pencil determinant is a square
    # up to scalar, so its discriminant vanishes.
    a=restrict(Q[0],L[0])
    b=restrict(Q[1],L[0])
    c=restrict(add(*Q),L[0])-a-b
    return [c*c-4*a*b]

# The same straight-line program run on coefficient one-norm bounds.
# This certifies that all final coefficients fit in signed radix digits.
class Bound:
    __slots__=('v',)
    def __init__(self,n): self.v=abs(n)
    def __add__(self,b):return Bound(self.v+(b.v if isinstance(b,Bound) else abs(b)))
    __sub__=__rsub__=__radd__=__add__
    def __mul__(self,b):return Bound(self.v*(b.v if isinstance(b,Bound) else abs(b)))
    __rmul__=__mul__
    def __neg__(self):return self

def digits(w,bits):
    h=1<<(bits-1)
    r=[]
    while w:
        w,v=divmod(w+h,h+h)
        r.append(v-h)
    return r
def prep(forms,delta,k,i,grid=False):
    # Coefficients of all initial polynomials have degree <=4 and
    # one-norm < 2^60 by the explicit bound below.
    assert max(sum(map(abs,q)) for q in forms)*(10*k+2)**2*16 < 2**60
    R=rows(forms,delta,k,i,1<<64)
    norms=[tuple(Bound(sum(map(abs,digits(x,64)))+(24*k*k if j==5 else 0))
                 for j,x in enumerate(r)) for r in R]
    pl=plan(R)
    def leading(h):
        # The normal of L is independent of the three weights and
        # quadratic in H. Consequently this test has degree at most 4.
        L,Q=transform(rows(forms,delta,k,i,h),pl)
        u,v,_=L[0]
        return all(quad(q,(v,-u,0))==0 for q in Q)
    drop=pl[0]==2 and all(leading(h) for h in range(5))
    pl=pl+(drop,)
    lim=max(x.v for x in project(norms,pl))
    bits=max(64,lim.bit_length()+2)
    B=1<<bits
    V=rows(forms,delta,k,i,B)
    assert pl[:3]==plan(V)
    J=24*k*B*B
    if grid:
        sample=[(h,rows(forms,delta,k,i,h)) for h in range(-10,11)]
    def calc(w):
        r=[q[:5]+(q[5]-j*J,) for q,j in zip(V,w)]
        ps=project(r,pl)
        if grid:
            # Independent evaluation also certifies unpacking. The projected
            # degrees are at most 20, so 21 integer values determine each.
            allc=[digits(x,bits) for x in ps]
            assert all(len(x)<=21 for x in allc)
            for h,rs in sample:
                z=24*k*h*h
                exact=project([q[:5]+(q[5]-j*z,) for q,j in zip(rs,w)],pl)
                for j,cs in enumerate(allc):
                    v=0
                    for b in reversed(cs):v=v*h+b
                    assert v==exact[j]
        for x in ps:
            if x:
                c=digits(x,bits)
                assert len(c)<=21
                while c and c[0]==0:c.pop(0)
                g=gcd(*c)
                return [i//g for i in c]
        return []
    return calc,pl,bits
