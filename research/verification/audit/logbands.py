"""Independent exact identities from the unabridged Patch, Log and Bands notes."""
import sympy as s
assert __debug__
def check(a,b=0):
    c=s.cancel(a-b)
    assert c==0,c
X,Y,u,v,a,b,c,t=s.symbols('X Y u v a b c t')
K=u*v*(u-v)
d=s.symbols('d0:7')
def shift(h):return sum(d[j]*h**j/s.factorial(j) for j in range(7))
def stencil(f,dx,dy):
    L=lambda h:f(h)+f(-h)-2*f(0)
    U=-f(dx-dy)+f(dx)+f(-dy)-f(0)
    V=-f(-dx+dy)+f(-dx)+f(dy)-f(0)
    return L(dx),L(dy),U,V
A,B,U,V=stencil(shift,t*u,t*v)
corr=s.Poly(s.expand(A*B-(U**2+V**2)/2),t)
for order in range(6):check(corr.nth(order))
check(corr.nth(6),-K**2*(d[2]*d[4]+d[3]**2)/4)
f=a*X**4+b*X**2*Y+c*Y**2
D=f.diff(X,2)*f.diff(Y,2)-f.diff(X,Y)**2
check(D-K**2*(f.diff(X,2)**2).diff(X,2)/8,
    (24*a*c-4*b*b-216*a*a*K*K)*X**2+(4*b*c-12*a*b*K*K)*Y)
L,M,U,V=stencil(lambda h:a*(X+h)**4+b*(X+h)**3,u,v)
check((V-U)/2,-K*(12*a*X+3*b))
for i,h in [(L,u),(M,v),((U+V)/2,None)]:
    check(i-i.subs(X,0),(h*h if h is not None else u*v)*(12*a*X**2+6*b*X))
print('35 OK, Patch Taylor correction through degree six, quartic and both shifts')
# Differentiate the univariate constraint, keeping every term.
C,k=s.symbols('C k')
G,z,g,d1,d2,d3=s.symbols('G z g d1 d2 d3')
rel=G*g-C*z*z-k*(g*d2+d1*d1)
derivative=sum(rel.diff(q)*dq for q,dq in [(G,C*z+X*g),(z,g),(g,d1),(d1,d2),(d2,d3)])
check(derivative,(G-3*k*d2)*d1-g*(C*z-X*g+k*d3))
r,Z,gamma=s.symbols('r Z gamma')
R=Z/(1+Z)
check(R+gamma*R**2-Z+gamma*Z**2,(gamma-s.Rational(1,2))*(Z**2+R**2)+(Z-R)**2/2)
x,y=s.symbols('x y',nonzero=True)
B=x+1/x-2;D=y+1/y-2
U=-(x-1)*(1/y-1);V=-(1/x-1)*(y-1)
check(B*D,U*V)
check((x-1)*D,x*V-U)
check((x-1)*U,x*(1-1/y)*B)
check((x-1)*V,(y-1)*B)
print('35 OK, Log Laurent symbols, recurrence and differentiated constraint')
w,W,C,T,X,Y,Z,u,v,U,V=s.symbols('w W C T X Y Z u v U V')
check((2+u*u+v*v)*(2+U*U+V*V)-(2+u*U+v*V)**2,
      2*(u-U)**2+2*(v-V)**2+(u*V-v*U)**2)
check(t*C*(2*Y*(w*Y+u*X+v*Z)-2*(1-t)*w*Y**2+t*C*(X**2+Z**2)),
      (t*C*X+u*Y)**2+(t*C*Z+v*Y)**2+Y**2*(2*t*t*C*w-u*u-v*v))
check((T*T*Y-t*t*X)*(Y-X),(T*T+t*t)*(Y-X)**2/2+(T*T-t*t)*(Y+X)*(Y-X)/2)
# Check the re-indexing of the negative terms on finite arrays, not a periodic extension.
for m in range(2,10):
    H=12
    def h(i):return (H-abs(i))**2 if abs(i)<H else 0
    def e(i,j):return ((7*i**2+3*i*j+j**3)%97)**2 if 0<j<m else 0
    cols=range(-H-1,H+2)
    check(sum(h(i)*(e(i-1,j)+e(i,j+1)) for i in cols for j in range(m)),
          sum((h(i)+h(i+1))*e(i,j) for i in cols for j in range(1,m)))
print('35 OK, Bands mixed term, cutoff and shifted energy at both endpoints')
