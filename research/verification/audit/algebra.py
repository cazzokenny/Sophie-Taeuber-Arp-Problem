"""Alternative checks using polynomial elimination. Requires SymPy."""
import sympy as S
from itertools import combinations
assert __debug__
def eq(u,v=0):
    assert S.cancel(u-v)==0,(u,v)
def det(x,y):
    return x[0]*y[1]-x[1]*y[0]
def area(poly):
    return sum(det(a,b) for a,b in zip(poly,poly[1:]+poly[:1]))
def layout():
    e=[(1,0),(-1,1),(0,-1)]
    r=[(2,-1),(-1,5),(-1,-4)]
    assert all(det(x,y)!=0 for x,y in combinations(e+r,2))
    a,b,t,d,H,i,j,k=S.symbols('a b t d H i j k')
    z=[(1,5),(3,4),(2,9)];o=[(15,0),(0,15),(0,0)]
    v=[(11,0),(1,14),(0,1)]
    assert area(z)==9
    L=[2*b-a,b-2*a,a+b]
    R=[5*a+2*b,10*a+b,4*b-2*a]
    args=[(H-i,j),(H-j,k),(H-k,i)]
    for n in range(3):
        w=(n+1)%3
        p=[v[n],o[n],v[w],z[w]]
        assert area(p)==[128,32,56][n]
        assert all(det(S.Matrix(p[(h+1)%4])-S.Matrix(p[h]),
                       S.Matrix(p[(h+2)%4])-S.Matrix(p[(h+1)%4]))>0 for h in range(4))
        M=S.Matrix.hstack(*[S.Matrix(x) for x in [e[n],e[w],r[w],r[n]]])
        C=-M[:,2:].inv()*M[:,:2]
        pars=[a,b,*(C*S.Matrix([a,b]))]
        P=[S.zeros(2,1)]
        for h,y in enumerate(pars):
            P.append(P[-1]+y*M[:,h])
        assert S.simplify(P.pop())==S.zeros(2,1)
        eq(9*area(P),L[n]*R[n])
        assert S.det(S.Matrix([L[n],R[n]]).jacobian([a,b]))!=0
    u,v,w=[l.subs({a:x,b:y},simultaneous=True) for l,(x,y) in zip(L,args)]
    eq(u,v+w)
    print('13 OK, independent matrix inversion, determinants, three factorizations and linear obstruction')
def poly():
    N,x,y,c,B,D,b,d=S.symbols('N x y c B D b d')
    p=1/(2*N);h=N+p;t=(1+p*p/2)/h
    eq(h*(h-t)-p*p/2,N*N);eq(N*(N-p)-S.Rational(1,2),N*N-1)
    for r in [1,2]:
        c=r/N;h=1+c;t=(3/N+c*c/2)/h
        eq(h*(h-t)-c*c/2,(N-2*(N-r)/3-1)*3/N)
        eq(h-2*t,((N-r)/3+r-2)*3/(N*h))
    print('03, 07, 19 OK, residual area identities')
    X=S.Matrix(S.symbols('X:3'));Y=S.Matrix(S.symbols('Y:3'))
    G=S.diag(1,3,3);dot=lambda x,y:(x.T*G*y)[0]
    eq(dot(X,X)*dot(Y,Y)-dot(X,Y)**2,sum(G[i,i]*G[j,j]*(X[i]*Y[j]-X[j]*Y[i])**2 for i,j in combinations(range(3),2)))
    print('08 OK, weighted Gram determinant')
    c,z,A,m=S.symbols('c z A m')
    eq(2*((A+z*z/2)/(D-c)-(A+c*c/2)/D)*(D-c),c*(2*(A+c*c/2)/D-c)+z*z)
    eq(A/z+z/2-A/c-c/2,(c-z)*(2*A-c*z)/(2*c*z))
    print('35 OK, matched rows and threshold inequality identity')
layout()
poly()

def junctions():
    # Reconstruct by polygon clipping, starting with the original six corners.
    def clip(poly,a,b,t):
        out=[]
        for P,Q in zip(poly,poly[1:]+poly[:1]):
            f=a*P[0]+b*P[1]-t
            g=a*Q[0]+b*Q[1]-t
            if f<=0:out.append(P)
            if f*g<0:
                assert abs(f-g)==1 or all((f*y-g*x)%(f-g)==0 for x,y in zip(P,Q))
                out.append(tuple((f*y-g*x)//(f-g) for x,y in zip(P,Q)))
        return out
    tested=0
    for s in range(1,15):
        H=[(-s,0),(0,-s),(s,-s),(s,0),(0,s),(-s,s)]
        def cut(*cs):
            P=H
            for c in cs:P=clip(P,*c)
            return area(P)
        for h in range(1,s+1):
            def tip(t):return 2*t*(t+s-h)-max(0,t-h)**2-max(0,t-s)**2
            for u in range(1,s+h):
                for v in range(1,min(u+1,s+h-u)):
                    L=cut((1,0,u-s),(1,1,u-h))
                    R=cut((-1,0,v-h),(-1,-1,v-s))
                    A=cut((0,-1,h-s),(-1,-1,h-u),(1,0,h-v))
                    B=cut((0,1,s-h),(-1,0,s-u),(1,1,s-v))
                    assert L==tip(u) and R==tip(v) and L+R+A+B==6*s*s
                    assert A==2*s*h+h*h-sum(t*t-max(0,t-h)**2 for t in [u,v])
                    tested+=1
    print('04 and 05 OK, independent four-region polygon clipping',tested)
    counts=0
    for k in range(2,501):
        primes=S.factorint(k)
        if max(primes.values())>1:continue
        yes=(14==k or (len(primes)>=3 if 3 in primes else len(set(primes)-{2})>=2))
        found=k%14==0 or any((u*v)%k==0 and u%3==v%3==(u*v//k)%3
            for u in range(1,k) for v in range(1,min(u,k-u)+1))
        assert yes==found,k
        counts+=1
    print('04 OK, direct U,V test against the prime factor criterion',counts)
    checks=chords=0
    for s in range(2,17):
        H=[(-s,0),(0,-s),(s,-s),(s,0),(0,s),(-s,s)]
        for a,b in [(1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1)]:
            for r in range(1,s+1):
                assert area(clip(H,a,b,r-s))==r*(2*s+r)
                chords+=1
        for c in range(1,s+1):
            G=clip(clip(H,1,0,c),1,1,c)
            for u in range(1-s,c):
                for v in range(min(s,c-u)):
                    W=clip(clip(G,1,0,u),1,1,u+v)
                    N=clip(clip(G,0,-1,-v),-1,-1,-u-v)
                    E=clip(clip(G,-1,0,-u),0,1,v)
                    assert area(W)==2*(s+u)*(s+u+v)-max(u,0)**2-max(u+v,0)**2
                    assert area(N)==2*(c-u-v)*(s-v)-max(-u-v,0)**2
                    assert area(E)+area(W)+area(N)==area(G)
                    if v==0 and u>=0:
                        assert area(E)==area(N)==2*(c-u)*s
                        assert set(W)==set(clip(clip(H,1,0,u),1,1,u))
                    checks+=1
    print('04, 05, 06 OK, six-normal cap tests',chords,'and clipped Y configurations',checks)
    x,y,h,i,j,v,u,d,m,p=S.symbols('x y h i j v u d m p')
    for hi in [True,False]:
        f=2*x*y-((y-1)**2 if hi else 0)-2*j
        g=2*(h-y)*(1-y+x)-(0 if hi else (1-y)**2)-2*i
        # eliminate x, with i,j in area units
        r=S.resultant(f,g,x)/2
        eq(r,y**3-h*y**2-(1+2*i+2*j)*y+h*(1+2*j) if hi else
            y**3-2*h*y**2+(2*h-1-2*i-2*j)*y+2*h*j)
    w=2*(1+u)*(1+u+v)-u**2-(u+v)**2
    z=(1-3*m/p-u-v)*(1-v)
    eq(p*(v**3+v**2), (8*p-12*m-p*w)*v+4*p*z-6*p+12*m+p*w)
    print('06 OK, both nested cubics via resultants and the nonnegative branch')
    a,b,c,s,V,U=S.symbols('a b c s V U')
    left=(2*a*V+a*a-c*c)*p
    right=(2*(s-a)*V+(s-a)**2-(s-b)**2)*p
    eq((s-a)*left-a*right,p*(a*(b*b+c*c-2*a*a)+s*(3*a*a-c*c-2*a*b)))
    # Exact mod-8 implication at a common pole. U represents 8V.
    residues={U for U in range(8) for p in [1,3,5,7] for L in [1,3,5,7] for a in range(0,8,2)
       for c in range(8) if (a*a-c*c+p*p*L*L*U)%8==0 and ((2*p*L-a)*U)%8==0}
    assert not residues.intersection({1,2,3}),residues
    print('06 OK, zigzag elimination and possible residues of 8V:', sorted(residues))
junctions()

def contacts():
    from fractions import Fraction as Q
    # Original potential and all possible choices at a point, tested without
    # adopting the first-applicable convention used in the formalization.
    tested=0
    for p in (5,7,11):
        ok=lambda x:x.denominator%p!=0
        def values(x,y):
            vals=[v for a,v in [(x,x*y),(y,-x*y),(x+y,(x+y)*y)] if ok(a)]
            return set(vals or [Q(0)])
        coords=[Q(i,p**2) for i in (-p*p,-p-1,-p,-1,0,1,p,p+1,p*p)]+[Q(1,2),Q(2,3)]
        for x in coords:
            for y in coords:
                for dx,dy,c in [(1,0,y),(0,1,x),(-1,1,x+y)]:
                    for l in coords+[Q(p),Q(p*p),Q(p,2)]:
                        if not l:continue
                        X,Y=x+l*dx,y+l*dy
                        if not (ok(c) or ok(c*l)):continue
                        for f in values(x,y):
                            for g in values(X,Y):
                                assert ok(x*Y-y*X+f-g)
                                tested+=1
    print('05 and 30 OK, direct deleted-seam identities including ties',tested)
    c,u,v=S.symbols('c u v')
    def bridge(uy,vz):
        y=u if uy else u-c
        Y=v-c if vz else v
        F=-c*y if uy else u*y
        G=v*Y if vz else -c*Y
        return c*(Y-y)+F-G
    eq(bridge(True,False),2*c*(v-u))
    eq(bridge(False,True),2*c*(v-u)+u*u-v*v)
    eq(bridge(True,True),-c*c+2*c*(v-u)-v*v)
    eq(bridge(False,False),c*c+2*c*(v-u)+u*u)
    x,y,z,a,b,c=S.symbols('x y z a b c')
    F=[(x-2*a)*y,(y-2*b)*(-x-y),(-x-y-2*c)*x]
    eq(F[1]-F[0]-2*a*b-b*b,-2*(x-a)*(y-b)-(y-b)**2)
    eq(F[2]-F[0]+2*c*a+a*a,2*(-x-y-c)*(x-a)+(x-a)**2)
    # Independent check of the cyclic multiplier in the printed proof.
    eq(2*a*b+b*b+2*b*c+c*c+2*c*a+a*a,(a+b+c)**2)
    print('05 and 31 OK, four bridge formulas, two residuals and cyclic multiplier')
contacts()
def thin():
    # Independent primality check by trial division. Only the eight fixed
    # sector applications require this computation.
    from math import isqrt
    P=119989756886297
    assert P%2 and all(P%i for i in range(3,isqrt(P)+1,2))
    ks=(254744,289779,716677,833152,1198076,1575863,1657303,1692338)
    assert all(0<24*k*k<P for k in ks)
    print('26 OK, all odd divisors through',isqrt(P),'tested. Eight clips in (0,1).')
    l,r,d,u,v,h,k,t,b,z=S.symbols('l r d u v h k t b z')
    # Direct trapezoidal integration of top and bottom, each with one kink.
    area=h*(r-l)-d*((r-u)**2+(v-l)**2)
    for m,w in [(u,v),(v,u)]:
        eq(area,(h-2*d*(v-l))*(r-l)+d*((r-l)**2-(r-m)**2-(r-w)**2))
    B,C,E,F=S.symbols('B C E F')
    a,bh=S.symbols('a bh')
    g=(C-B)*(a-d*t)+(F-E)*(bh-d*(1-t)**2/(1-b))
    raw=C*(a-2*d*t)-B*a+F*(bh-2*d*(1-t))-E*bh
    L=(1-t)**2/(1-b)
    eq(g-raw+F*(k-d)-B*(k+d),B*(-k-d*(1-t))+C*d*t+E*d*L+F*(k-d+2*d*(1-t)-d*L))
    print('26 OK, both switch orders and all four endpoint coefficients')
thin()
def supports():
    H=S.Matrix(S.symbols('h:6'));K=S.Matrix(S.symbols('k:6'))
    C=S.Matrix(6,6,lambda i,j:-1 if i==j else int((i-j)%6 in [1,5]))
    assert C.eigenvals()=={-3:1,-2:2,0:2,1:1} and C.rank()==4
    assert C*S.Matrix([[1,0],[1,1],[0,1],[-1,0],[-1,-1],[0,-1]])==S.zeros(6,2)
    A=lambda x:(x.T*C*x)[0]
    a,b,c=(H[i]+H[i+3] for i in range(3))
    eq(sum(H)**2-6*A(H),2*((a-b)**2+(b-c)**2+(c-a)**2)+3*sum((-1)**i*H[i] for i in range(6))**2)
    u,v=S.symbols('u v')
    eq(A(u*H-v*K),u**2*A(H)+v**2*A(K)-2*u*v*(H.T*C*K)[0])
    print('01 and 02 OK, eigenvalue multiplicities, translation kernel and support identities')
supports()

def traps():
    from math import isqrt
    # Coordinates along the oblique basis, doubled Euclidean determinants
    # in coordinate area. Check the switch at t=r-u inclusively.
    def cuts(H,a,b,c):
        V=[]
        for M,N in zip(H,H[1:]+H[:1]):
            x=a*M[0]+b*M[1]-c
            y=a*N[0]+b*N[1]-c
            if x<=0:V.append(M)
            if x*y<0:
                assert all((v*x-u*y)%(x-y)==0 for u,v in zip(M,N))
                V.append(tuple((v*x-u*y)//(x-y) for u,v in zip(M,N)))
        return V
    tests=0
    for r in range(3,24):
        for u in range(2,r):
            H=[(0,0),(u,0),(u,r-u),(0,r)]
            for s in range(1,u):
                for t in range(1,r-s):
                    L=area(cuts(cuts(H,1,0,s),1,1,s+t))
                    R=area(cuts(cuts(H,-1,0,-s),0,1,t))
                    T=area(cuts(cuts(H,0,-1,-t),-1,-1,-s-t))
                    assert L==s*(s+2*t) and L+R+T==2*r*u-u*u
                    if t<=r-u: assert R==2*(u-s)*t
                    if t>=r-u: assert T==(r-t)**2-s*s
                    tests+=1
    print('05 and 14 OK, section switch and all three areas',tests)
    p,m,n,t,U,V,C,X,Y=S.symbols('p m n t U V C X Y')
    eq((3*m*m+2*p*n)**2-(3*m*m+2*p*t)**2,4*p*(n-t)*(3*m*m+p*(n+t)))
    eq(((3*X-Y)*(2*C-X-Y)).subs({X:V+U,Y:3*(V-U)}),12*U*(C-2*V+U))
    eq((X*Y).subs({X:V+U,Y:3*(V-U)}),3*(V**2-U**2))
    # Rational square iff the integer discriminant is a square.
    base=good=arms=0
    for p in S.primerange(11,200):
        for m in range(2,p//3+1):
            arms+=1
            for n in range(2,m+1):
                for i in range(1,n):
                    d=(3*m*m+2*p*n)**2-24*p*i*m*m
                    assert d<0 or isqrt(d)**2!=d
                    base+=1
            u=6*m*m
            D=2*p*m
            a=D//m
            r=a+u//2
            if r<=u:
                assert 3*m*m>=2*p
                continue
            assert r<D and 3*m*m<2*p and (2*r-u)*u*p==6*D**2
            R=D+u-r
            for j in range(m-2):
                assert R-a>u and u*a*p==3*D**2
                R-=a
            assert R==r
            good+=1
    print('14 OK, no square among base-cut tests',base,'arms',arms,'actual successful third-direction chains',good)
traps()

def small_counts():
    # Independent elimination in unit coordinates, with no denominator lemma.
    # Test all weights, including those outside the ordered chamber.
    x,y=S.symbols('x y')
    A=2*(1-y)*(1-x-y)
    C=2+4*x+2*y-y*y
    n=0
    for k in range(3,10):
        for i in range(1,k):
            for j in range(1,k-i):
                elim=S.resultant(k*A-6*i,k*C-6*j,x)
                for v in S.polys.polytools.ground_roots(elim):
                    u=(S.Rational(6*j,k)-2-2*v+v**2)/4
                    if v>=0 and u>=0 and u+v<1:
                        assert v==0 and i==k-i-j
                        n+=1
    caps=[(k,i) for k in range(2,24) for i in range(1,k//2+1)
       if S.sqrt(1+S.Rational(6*i,k)).is_rational]
    assert caps==[(k,k//2) for k in range(2,24,2)]
    u=S.resultant(3*(1-x)*y-1,3*x*(2*y+x)-2,y)
    assert set(S.polys.polytools.ground_roots(u))=={-1}
    # Check the two excluded half-cap resultants from Study 01 directly.
    a,b,c=S.symbols('a b c')
    T=S.Rational(3,4)
    c=(T-a*a)/(2*a)
    Q=2*b*(2-c)-b*b-a*a-T
    for T2,degree in [(2*(1-b)*(2-c-b),7),(3-4*b+b*b-c*c,8)]:
        f=S.resultant(Q,T2-T,b)
        poly=S.together(f).as_numer_denom()[0]
        assert S.degree(poly,a)==degree and not S.polys.polytools.ground_roots(poly)
        coef=S.Poly(poly,a,domain=S.ZZ).primitive()[1].all_coeffs()
        assert all(sum(int(z)*x**(degree-j)*y**j for j,z in enumerate(coef))%13
                   for x in range(13) for y in range(13) if x or y)
    print('01 and 02 OK, admissible Y weight triples',n,'central cap tests',len(caps),'rhombus and half-trapezoid eliminations')
small_counts()

def skew_check():
    # Derive the quotient and its derivative directly, with unrelated
    # residual vectors for two faces of the same sign chamber.
    A,x,y,r,s,f,g,h,z=S.symbols("A x y r s f g h z",real=True)
    B=(A+r*r+s*s)/x
    C=(A+f*f+g*g)/y
    eq((x-y)*(B-C)-(r-f)**2-(s-g)**2,
       -A*(x-y)**2/(x*y)-x*y*((r/x-f/y)**2+(s/x-g/y)**2))
    V=(A+(r+f*z)**2+(s+g*z)**2)/(x+h*z)
    dB=S.diff(V,z).subs(z,0)
    eq(h*dB-f*f-g*g,-(A*h*h+(h*r-x*f)**2+(h*s-x*g)**2)/x**2)
    w=x+S.I*y
    D=(A+(r+S.I*f)**2+(s+S.I*g)**2)/w
    eq(y*S.im(D)-f*f-g*g,-(A*y*y+(y*r-x*f)**2+(y*s-x*g)**2)/(x*x+y*y))
    eq((y-x)*B-(f-r)*r-(g-s)*s, y*B-(A+f*r+g*s))
    # Exact matrices of nontrivial corank. The free skew part need not
    # vanish and the projected residuals have two independent rows.
    cases=0
    for p in range(3,11):
        for n in range(1,p+1):
            W=S.diag(*([1]*n+[0]*(p-n)))
            L=S.Matrix(1,p,lambda i,j:(j+1 if j<n else 0))
            M=S.Matrix(2*p,p,lambda i,j: ((i+1)*(j+2)+2*i)%11-5 if j<n else 0)
            J=S.Matrix(p,p,lambda i,j:(i-j) if i<n and j<n else 0)
            Z=3*L.T*L+M.T*M+J+S.eye(p)-W
            assert W.T*Z+Z.T*W==6*L.T*L+2*M.T*M
            assert (W+Z).det()!=0
            l=S.Matrix([i+1 for i in range(p)])
            b=Z*l+(S.eye(p)-W)*l
            d=(W+Z).inv()*(b-Z*l)
            assert W*d==S.zeros(p,1) and L*d==S.zeros(1,1) and Z*(l+d)==b
            cases+=1
    print("39.01 direct secant, derivative, imaginary part, radial identity and",cases,"exact support systems OK")
skew_check()

def prescribed_orthants():
    from fractions import Fraction as Q
    # A=(a a^T), b perpendicular to a. Compress each A_i to one
    # active coordinate. The null directions are exactly the line R a.
    H,C,U,V=S.symbols("H C U V");D=1-C
    x=U+C*H;y=V+D*H
    eq((H-C*x-D*y)**2-4*C*D*x*y,(C*U-D*V)**2-4*C*D*(U+V)*H)
    count=0
    for r in [Q(3,5),Q(4,5),Q(5,13),Q(12,13),Q(7,25),Q(24,25)]:
        C=r*r;D=1-C
        for u in [Q(1,11),Q(1),Q(27),D]:
            for v in [Q(1,5),Q(1),Q(31),C]:
                h=(C*u-D*v)**2/(4*C*D*(u+v))
                xx=u+C*h;yy=v+D*h
                assert h>=0 and xx>0 and yy>0
                delta=h-C*xx-D*yy
                assert delta**2==4*C*D*xx*yy and delta<0
                count+=1
    print("08.04 symbolic elimination and",count,"rank-one projection systems. Two open orthants occupied in each.")
prescribed_orthants()
