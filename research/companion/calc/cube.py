"""Independent exact checks for Paper 38. No imports from the original verifier."""
from itertools import product, combinations
from pathlib import Path
from collections import Counter
from math import gcd
from ast import literal_eval
import re
root=Path(__file__).resolve().parent
original=(root/'raw/cube.txt').read_text()
def cube():
    hist=Counter()
    for parts in product(range(3),repeat=4):
        # The four opposite vertices can be coloured independently.
        ok=[set(range(3))-set(parts[:i]+parts[i+1:]) for i in range(4)]
        for opposite in product(*ok):
            tr=0
            for i,j in combinations(range(4),2):
                k,l=set(range(4))-{i,j}
                tr+=len({parts[i],parts[j],opposite[k],opposite[l]})==3
            levels={0:parts[0]}
            t=parts+opposite
            for _ in range(3):
                for i,j in product(range(4),range(4,8)):
                    if j-i==4: continue
                    if i in levels or j in levels:
                        if i not in levels:i,j=j,i
                        value=levels[i]+(1 if (t[j]-t[i])%3==1 else -1)
                        assert levels.setdefault(j,value)==value
            span=max(levels.values())-min(levels.values())
            assert (span<=2)==(len(set(parts))==1 or len(set(opposite))==1)
            hist[span,tr]+=1
    assert hist=={(1,0):6,(2,3):48,(2,4):36,(3,6):24}
    print('Proper colourings, by height span and number of trapezoid faces',sorted(hist.items()))
def descent(A,B):
    allowed=[]
    for d in range(-abs(B),abs(B)+1):
        if not d or B%d or any(d%(i*i)==0 for i in range(2,1+int(abs(d)**0.5))): continue
        if d<0 and B>0 and (A<=0 or A*A<4*B):continue
        for p,t in [(2,9),(3,4),(5,4)]:
            m=p**t
            squares=set(x*x%m for x in range(m))
            # Scale a unit coordinate to 1 in the primitive quartic.
            if not (any((d*x*x+A*x+B//d)%m in squares for x in squares)
                     or any((d+A*y+(B//d)*y*y)%m in squares for y in squares if y%p==0)):
                break
        else: allowed.append(d)
    return allowed
def curves():
    models=re.findall(r'^  E (-?\d+) (-?\d+) covers (\[.*?\]) (\[.*?\]) torsion \| (\d+) reductions (.*)$',original,re.M)
    assert len(models)==31
    checks=0
    for j,(a,b,c,d,g,r) in enumerate(models):
        A,B,G=map(int,(a,b,g))
        D=A*A-4*B
        pos=descent(A,B)
        neg=descent(-2*A,D)
        assert len(pos)*len(neg)==4 and set(pos)==set(literal_eval(c)) and set(neg)==set(literal_eval(d)),(A,B,pos,neg,c,d)
        allpoints=[]
        for p in range(7,44,2):
            if any(p%k==0 for k in range(2,p)) or not B*D%p:continue
            # Count actual affine pairs and the point at infinity.
            count=1+sum((y*y-x*(x*x+A*x+B))%p==0 for y in range(p) for x in range(p))
            allpoints.append((p,count))
        assert allpoints==literal_eval(r) and gcd(*(x[1] for x in allpoints))==G
        # Check the torsion bound with residue characteristic omitted for its own primary part.
        from math import prod
        bound=allpoints[0][1]*allpoints[1][1]
        for ell in range(2,bound+1):
            if bound%ell or any(ell%j==0 for j in range(2,ell)):continue
            def part(n):
                v=1
                while n%ell==0:n//=ell;v*=ell
                return v
            assert min(part(v) for q,v in allpoints if q!=ell)==part(G)
        checks+=len(allpoints)
        print('Model',j+1,A,B,'images bounded by',pos,neg,'gcd',G)
        yield A,B,G,allpoints
    print('Completed 31 paired descents and',checks,'finite-field counts')
lean='''import Std
namespace Cube
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
-- Fix the first colour to zero by a cyclic permutation.
def uniform (a b c d : Nat) : Bool := a==b && b==c && c==d
def code (i : Nat) : Nat :=
 let a := 0
 let b := i%3
 let c := i/3%3
 let d := i/9%3
 let e := i/27%3
 let f := i/81%3
 let g := i/243%3
 let h := i/729%3
 if a==f || a==g || a==h || b==e || b==g || b==h ||
    c==e || c==f || c==h || d==e || d==f || d==g then 0
 else
   let w := fun j k l m : Nat => if j==k && l==m then 0 else 1
   let n := w a b g h + w a c f h + w a d f g +
            w b c e h + w b d e g + w c d e f
   if uniform a b c d || uniform e f g h then 1+n else 10+n
def valid (start : Nat) :=
 ((List.range 81).map fun i => code (start+i)).filter (· != 0)
'''
def generate():
    global lean
    cube()
    def check(name,statement):
        global lean
        lean+='theorem '+name+' : '+statement+' := by decide +kernel\n#print axioms '+name+'\n'
    def code(i):
        a=[0]+[i//(3**j)%3 for j in range(7)]
        if any(a[j]==a[k+4] for j,k in product(range(4),repeat=2) if j!=k):return 0
        n=sum(len({a[j],a[k],*(a[4+t] for t in set(range(4))-{j,k})})==3 for j,k in combinations(range(4),2))
        return n+(1 if len(set(a[:4]))==1 or len(set(a[4:]))==1 else 10)
    for i in range(27):
        check('class'+str(i),'valid '+str(i*81)+' = '+str([code(j) for j in range(i*81,(i+1)*81) if code(j)]))
    lean+='''
def tally (l : List Nat) (v : Nat) := 3 * (l.filter (· == v)).length
def distribution := let l := (List.range 27).flatMap (fun j => valid (81*j))
                    ([1,4,5,16].map (tally l),3*l.length)
theorem totals : distribution=([6,48,36,24],114) := by
  unfold distribution
  change ([1,4,5,16].map (tally _) , 3 * _ ) = _
  decide +kernel
#print axioms totals
-- The number of solutions over each indicated residue field, including infinity.
def count (a b p : Nat) :=
 let sq := (List.range p).map (fun y => y*y%p)
 1+((List.range p).map (fun x =>
   (sq.filter (· == (x*(x*x+a*x+b))%p)).length)).sum
def good (a b : Int) (p : Nat) : Bool :=
 let m := Int.ofNat p
 decide (p>3) && (List.range p).all (fun i => i<2 || p%i != 0) &&
 (b*(a*a-4*b))%m != 0
def test (a b : Int) (data : List (Nat × Nat)) (bound : Nat) : Bool :=
 data.all (fun (p,c) =>
    good a b p && count (a%p).toNat (b%p).toNat p == c) &&
 (data.map Prod.snd).foldl Nat.gcd 0 == bound
'''
    for i,(a,b,g,rows) in enumerate(curves()):
        # Keep a smallest sublist giving the same gcd. All rows checked in Python.
        small=min((subset for k in range(1,len(rows)+1) for subset in combinations(rows,k)
                   if gcd(*(r[1] for r in subset))==g),key=lambda z:sum(t[0]**2 for t in z))
        check('model'+str(i+1),f'test ({a}) ({b}) {list(small)} {g} = true')
    lean+='end Cube\n'
    (root.parent/'lean/Poly/Cube.lean').write_text(lean)
if __name__=='__main__':generate()
