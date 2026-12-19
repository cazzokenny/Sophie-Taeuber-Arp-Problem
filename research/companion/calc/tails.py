from cases import *
from math import isqrt
def generate():
 out='''import Std
namespace Suffix
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
structure Test where
  t : Int
  i : Int
  j : Int
  a : Int
  b : Int
  q : Nat
def prime (q : Nat) : Bool :=
  decide (5 ≤ q) && (List.range q).all (fun k => k < 2 || q%k != 0)
def test (r : Test) : Bool :=
 let d := r.a
 let b := r.b
 let i := r.i
 let j := r.j
 let u := r.t*b+d
 let q := (r.q : Int)
 let coeff := if r.t == 0 then [-d,d,(i+j)*b,-j*b] else
   [-3*d^2,2*d*u,u^2-2*i*d*b-4*d*j*b,-2*i*u*b,i^2*b^2]
 prime r.q && (b*d)%q != 0 && (List.range r.q).all (fun x =>
  coeff.foldl (fun v c => v*(x : Int)+c) 0 % q != 0)
structure Sq where
  n : Nat
  i : Nat
  a : Nat
  b : Nat
  root : Nat
def between (r : Sq) : Bool :=
 let v := (r.n*r.b-r.a)^2 + 4*r.a*r.b*(r.n-r.i)
 decide (r.i < r.n ∧ r.a < r.n*r.b ∧ r.root^2 < v ∧ v < (r.root+1)^2)
theorem noIntegerRoot (x z : Nat) (l : z^2 < x) (h : x < (z+1)^2) (k : Nat) :
    k^2 ≠ x := by
  intro e
  by_cases f : k ≤ z
  · have t := Nat.mul_le_mul f f
    simp only [Nat.pow_two] at *
    omega
  · have g : z+1 ≤ k := by omega
    have t := Nat.mul_le_mul g g
    simp only [Nat.pow_two] at *
    omega
#print axioms noIntegerRoot
'''
 rows=[]
 for r in csv.DictReader((raw/'exclusions.csv').open()):
  t,i,j,q=[int(r[k])for k in ['t','i','j','modulus']]
  d=F(r['D']);a,b=d.numerator,d.denominator
  assert all(q%v for v in range(2,isqrt(q)+1)) and a*b%q
  rows.append(f'⟨{t},{i},{j},{a},{b},{q}⟩')
  for z in range(q):
   if t:f=(i*b-z*(t*b+a))**2-2*a*z**2*(b*(i+2*j)-(t*b+a)*z)-3*a*a*z**4
   else:f=(1-z)*a*z**2+b*((i+j)*z-j)
   assert f%q
 squares=[]
 for r in csv.DictReader((raw/'squares.csv').open()):
  n,i=int(r['n']),int(r['i'])
  d=F(r['D']);a,b=d.numerator,d.denominator
  v=(n*b-a)**2+4*a*b*(n-i);k=isqrt(v);assert k*k<v<(k+1)**2 and n*b>a
  squares.append(f'⟨{n},{i},{a},{b},{k}⟩')
 for tag,typ,fn,lst in [('case','Test','test',rows),('sq','Sq','between',squares)]:
  print(tag,len(lst),len(set(lst)))
  for i in range(0,len(lst),100):
   g=lst[i:i+100]; nm=tag+str(i)
   out+=f'def {nm} : List {typ} := [\n  '+',\n  '.join(g)+']\n'
   out+=f'theorem valid{nm} : {nm}.length = {len(g)} ∧ {nm}.all {fn} = true := by decide +kernel\n#print axioms valid{nm}\n'
 (poly/'Suffix.lean').write_text(out+'end Suffix\n')
def frames():
 ts=[coords(raw/f'p139_{k}.csv') for k in range(3)]
 def S(T):return {tuple(sorted(p))for p in T}
 assert len(S(ts[0])&S(ts[1]))==137
 for T in ts[:2]:
  assert len(S(T)&S(ts[2]))==126
  assert S(T[:5]+T[18:])==S(ts[2][:5]+ts[2][18:])
 print('Two 139-piece transitions verified, 126 unchanged tiles each')
if __name__=='__main__':frames();generate()
