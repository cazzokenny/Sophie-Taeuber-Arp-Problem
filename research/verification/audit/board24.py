"""Independent sweep of the external board and finite transfer regressions."""
import ast
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

D=4435200
source=Path(__file__).resolve().parents[1]/"src/Poly/FrameData.lean"
rects=ast.literal_eval(next(s for s in source.read_text().splitlines()
                            if s.startswith("def coords ")).split(":=")[1].strip())
assert len(rects)==24 and len({w for _,_,w,h in rects})==24
assert len({v for _,_,w,h in rects for v in (w,h)})==48
assert all(0<=x<x+w<=D and 0<=y<y+h<=D and 24*w*h==D*D for x,y,w,h in rects)
def sweep(board, side, n):
    xs=sorted({0,side}|{v for x,y,w,h in board for v in (x,x+w)})
    ys=sorted({0,side}|{v for x,y,w,h in board for v in (y,y+h)})
    assert xs[0]==ys[0]==0 and xs[-1]==ys[-1]==side
    assert len(board)==n and all(w*h*n==side*side for x,y,w,h in board)
    for a,b in pairwise(xs):
        last=0
        for y,top in sorted((y,y+h) for x,y,w,h in board if x<=a<b<=x+w):
            assert y==last<top
            last=top
        assert last==side
    return len(xs),len(ys)

def sample(m,first):
    a=b=Q(1)
    board=[]
    for j in range(m,24,-1):
        if j%2==first:
            board.append((a-a/j,0,a/j,b))
            a-=a/j
        else:
            board.append((0,b-b/j,a,b/j))
            b-=b/j
    for x,y,w,h in rects:
        board.append((a*x/D,b*y/D,a*w/D,b*h/D))
    sweep(board,1,m)
    return [w for x,y,w,h in board]

def main():
    x,y=sweep(rects,D,24)
    print('platers and contributors, 24 rectangles, side',D,'area',D*D//24)
    print('distinct axis lengths 48, coordinate counts',x,y,'cells',(x-1)*(y-1))
    assert (x-1)*(y-1)==156
    count=vol=0
    for m in range(30,110):
        q=next((r for r in range(m-1,max(24,m//2),-1)
                if all(r%d for d in range(2,int(r**0.5)+1))),None)
        if q is None:
            continue
        ws=sample(m,1)+sample(m,0)
        assert len(ws)==len(set(ws))==2*m
        count+=1
        vol+=len(ws)
    print('smaller paired-square instances',count,'rectangles',vol)
    P,L=119989756886297,39996585628697
    m=(P-2)//3
    assert P==3*m+2 and (m-1)//2==19998292814382
    assert 24<L<m<2*L and m-L==68
    assert all(0<w<D<L and 0<h<D for _,_,w,h in rects)
    print('P',P,'m',m,'L',L,'family lower bound',(m-1)//2)
    print('Large parameters checked by identities. The large family is not enumerated.')

if __name__=='__main__':
    main()
