"""Independent finite tests for Study 10. Python standard library only."""
from functools import cache
from itertools import product
from math import isqrt

@cache
def powers(m):
    out = []
    for q in range(2, m+1):
        if m == 1:
            break
        j = 0
        while m%q == 0:
            j += 1
            m //= q
        if j:
            out.append((q,j))
    return tuple(out)

def code(D, m, x, ref):
    assert (D+x*x)%m == 0
    a = b = 1
    for q,j in powers(m):
        t,z,e = D,x,0
        while t%q == 0 and j>2:
            assert t%(q*q) == z%q == 0
            t,z,j,e = t//(q*q),z//q,j-2,e+1
        if t%q == 0:
            assert j in (1,2) and z%q == 0
            left = j == 1
            e += 1
        else:
            root = ref.setdefault((q,j,t), z)
            left = (2*(z-root))%(q**j)==0
            assert left or (2*(z+root))%(q**j)==0
            e += j
        if left:
            a *= q**e
        else:
            b *= q**e
    i,j = a.bit_length()-1,b.bit_length()-1
    k = 2*x >> (i+j)
    return a,b,(i,j,(((k<<i)+a-(1<<i))<<j)+b-(1<<j))

def check_roots():
    # Test all m, x in a box, even if they do not represent actual polygons.
    tests = list(range(1,257))+[2**i*3**j*5**2 for i in range(11) for j in range(6)]
    count = peak = 0
    for A in tests:
        via,seen,ref = {},{},{}
        for m in range(1,257):
            for x in range(m+1):
                if (2*A+x*x)%m:
                    continue
                a,b,key = code(2*A,m,x,ref)
                assert a*b<=m and m%(a*b)==0
                m0,x0 = via.setdefault((a,b),(m,x))
                assert m == m0 and 2*(x-x0)%(a*b)==0
                assert key[2]<3*m and key not in seen
                seen[key]=(m,x)
                count += 1
                peak = max(peak,m//(a*b))
    print('Doubled-area inputs',len(tests),'valid triples',count,'maximum compression',peak)

def shoelace(r):
    X = Y = t = 0
    for length,(dx,dy) in zip(r,((1,-1),(1,0),(0,1),(-1,1),(-1,0),(0,-1)),strict=True):
        x,y=X+dx*length,Y+dy*length
        t += X*y-Y*x
        X,Y=x,y
    assert X==Y==0
    return t

def check_shapes():
    # Independent enumeration by the six cyclic edge slots, closure and
    # the signed double area. Compare with the one-corner reduction.
    shapes,refs,labels={},{},{}
    examples=0
    for u,i,l,v in product(range(21),repeat=4):
        k,j=u+i-v,l+v-u
        r=(u,i,l,v,k,j)
        if min(r)!=0 or min(u+i,u+j,i+l)<=0:
            continue
        D=shoelace(r)
        if D%2 or D<=0:
            continue
        examples+=1
        orbit=[s[t:]+s[:t] for s in (r,r[::-1]) for t in range(6)]
        canon=min(orbit)
        A=D//2
        shapes.setdefault(A,set()).add(canon)
        N=1+isqrt(A-1)
        for h in orbit:
            if h[0] or h[1]>h[5]:
                continue
            _,m,_,x,_,n=h
            assert m<=2*N and 0<=x<=m and 2*m*n==D+x*x
            _,_,key=code(D,m,x,refs)
            assert labels.setdefault((A,key),canon)==canon
            assert max(key[:2])<(2*N).bit_length() and key[2]<6*N
    for A,s in shapes.items():
        N=1+isqrt(A-1)
        assert len(s)<=6*N*(2*N).bit_length()**2
    print('Oriented inputs',examples,'distinct shapes',sum(map(len,shapes.values())),
          'areas',len(shapes),'label entries',len(labels))
    print('At A=100 all canonical widths occur in the frame search.')
    s=set()
    for m in range(1,isqrt(200)+1):
        for x in range(m+1):
            n,rem=divmod(200+x*x,2*m)
            if rem or n<m:
                continue
            r=(0,m,n-x,x,m-x,n)
            assert shoelace(r)==200
            s.add(min(u[t:]+u[:t] for u in (r,r[::-1]) for t in range(6)))
    print('A=100 complete frame search',len(s),'classes')
    assert shapes[100]<=s

if __name__=='__main__':
    check_roots()
    check_shapes()
