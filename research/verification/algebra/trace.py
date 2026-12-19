"""Independent structural reader for routing and inventory checks."""
def parse(t):
    a,b=t[:2]
    assert a>=0 and b>=0
    p=2+2*(a+b)+(a+b)**2
    leaf=[]
    counts=[0,0,0,0]
    def visit(level):
        nonlocal p
        assert level<18
        tag=t[p];p+=1
        assert 0<=tag<4
        counts[tag]+=1
        if tag in (1,2):p+=2
        if tag in (1,3):
            assert t[p+1]>=1
            p+=2+t[p+1]
        if tag==0:
            j,pos,k=t[p:p+3];p+=3
            assert j>=0 and k>0
            leaf.append(j)
            for _ in range(k):
                p+=1
                for _ in range(6):
                    assert t[p] in (0,1) and t[p+1]>=0
                    p+=2+t[p+1]
        if tag in (1,2):visit(level+1)
        if tag==2:visit(level+1)
    visit(0)
    assert p==len(t)
    return leaf,counts
def split(s):
    k,r,i,t,c,g,u=s.split(' ',6)
    return (int(k),int(r),int(i),int(t),c,int(g)),list(map(int,u.split()))
