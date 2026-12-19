import LinearForms
import Patterns

/- A checker on the unreduced table. It uses no matrix from the
elimination program. Each column still denotes an original coordinate. -/
open Search74
namespace Linear78

abbrev Site := Pick × Nat

def sites (X : Table) : List Site :=
  X.zipIdx.flatMap fun j => j.1.map fun e => (e,j.2)

def normal (j : Nat) (d : Int) : Form :=
  let x := 2*j
  if d=0 then coord (x+1) 1 else
  if d=1 then coord x (-1) else
  if d=2 then plus (coord x (-1)) (coord (x+1) (-1)) else
  if d=3 then coord (x+1) (-1) else
  if d=4 then coord x 1 else plus (coord x 1) (coord (x+1) 1)

def mark (i : Nat) (d : Int) (x : Site) : Bool :=
  decide ((x.1.a=i ∧ x.1.d=d) ∨ (x.1.b=i ∧ (x.1.d+3)%6=d))

def upper (S : List Site) (i : Nat) (d : Int) : Form :=
  match S.find? (mark i d) with
  | some x => normal x.2 d
  | none => fixed 1

def offset (r : Nat) (S : List Site) (i : Nat) : Form :=
  match S.find? (fun x => x.1.a==i && rimSide r x.1) with
  | some x => normal x.2 x.1.d
  | none => fixed 0

def arc (r : Nat) (X : Table) (S : List Site) (i : Nat) : Form :=
  plus (sub (offset r S i) (offset r S ((i+r-1)%r))) (fixed (3-used turn X i))

structure Hex where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  deriving Repr, DecidableEq

def edge (p : Hex) : Hex :=
  ⟨p.f+p.b-p.a,p.a+p.c-p.b,p.b+p.d-p.c,p.c+p.e-p.d,p.d+p.f-p.e,p.e+p.a-p.f⟩

def prod6 (p q : Hex) : Int :=
  p.a*q.a+p.b*q.b+p.c*q.c+p.d*q.d+p.e*q.e+p.f*q.f

def tangentOK (k : Nat) (p : Hex) (t u : Int) : Bool :=
  let a := edge p
  let h := prod6 a p
  decide (0≤a.a ∧ 0≤a.b ∧ 0≤a.c ∧ 0≤a.d ∧ 0≤a.e ∧ 0≤a.f ∧
    0<h ∧ 0<u ∧ (k:Int)*t^2≤6*h*u^2)

def sum6 (a : Hex) (g : Int → Form) : Form :=
  plus (plus (plus (times a.a (g 0)) (times a.b (g 1)))
    (plus (times a.c (g 2)) (times a.d (g 3))))
    (plus (times a.e (g 4)) (times a.f (g 5)))

def tangent (S : List Site) (i : Nat) (p : Hex) (t u : Int) : Form :=
  sub (times u (sum6 (edge p) (upper S i))) (fixed t)

def span (k : Nat) (S : List Site) (i : Nat) (d : Int) : Form :=
  sub (times (2*(k:Int)) (plus (upper S i d) (upper S i (d+3)))) (fixed 3)

/-- Signed multipliers are internal to the equation constructor.
All outer combination weights are nonnegative by type. -/
inductive Step where
  | inside (j : Nat) (d : Int)
  | length (a b : Nat)
  | equation (a b : Nat) (back : Bool)
  | rim (i : Nat)
  | width (i : Nat) (d : Int)
  | cut (i : Nat) (p : Hex) (t u : Int)
  deriving Repr, DecidableEq

def seg (x y : Site) : Form :=
  let d := (x.1.d+5)%6
  sub (normal y.2 d) (normal x.2 d)
def diff (x y : Site) (back : Bool) : Form :=
  let e := sub (normal x.2 x.1.d) (normal y.2 x.1.d)
  if back then times (-1) e else e

def pair (S : List Site) (a b : Nat) (f : Site → Site → Line) : Option Line :=
  match S[a]?,S[b]? with
  | some x,some y => if reversePair x.1 y.1 then some (f x y) else none
  | _,_ => none

def read (r k : Nat) (X : Table) (S : List Site) : Step → Option Line
  | .inside j d => if j<X.length && axes.contains d then some ⟨sub (fixed 1) (normal j d),1⟩ else none
  | .length a b => pair S a b fun x y => ⟨seg x y,1⟩
  | .equation a b back => pair S a b fun x y => ⟨diff x y back,0⟩
  | .rim i => if i<r then some ⟨arc r X S i,0⟩ else none
  | .width i d => if i<k ∧ (d=0 ∨ d=1 ∨ d=2) then some ⟨span k S i d,0⟩ else none
  | .cut i p t u => if i<k && tangentOK k p t u then some ⟨tangent S i p t u,0⟩ else none

abbrev Proof := List (Nat × Step)
def combine (r k : Nat) (X : Table) (S : List Site) : Proof → Option Line
  | [] => some zero
  | (w,j)::l =>
    match read r k X S j,combine r k X S l with
    | some a,some b => some (merge w a b)
    | _,_ => none

def verify (n r k : Nat) (X : Table) (p : Proof) : Bool :=
  match combine r k X (sites X) p with
  | none => false
  | some a => bad n a

end Linear78
