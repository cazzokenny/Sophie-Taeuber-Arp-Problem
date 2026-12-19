import Plus.CrownChart
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
/-- A signed support, including the sum of neighbours for a missing edge. -/
inductive Form
  | slot (i : Nat)
  | neg (s : Form)
  | add (s t : Form)

def Form.read (q : Nat → K) : Form → K
  | .slot i => q i
  | .neg s => -s.read q
  | .add s t => s.read q+t.read q

theorem Form.linear (a b : Nat → K) (c : K) (s : Form) :
    s.read (plus a c b) = s.read a + c*s.read b := by
  induction s <;> simp only [Form.read,plus] <;> grind

theorem Form.allowed {d} {a : Nat → K} (h : ∀i,Coeff d (a i)) (s : Form) :
    Coeff d (s.read a) := by
  induction s with
  | slot i => exact h i
  | neg _ ih => exact .neg ih
  | add _ _ i j => exact .add i j

structure Face (T : Type) where
  a : T
  b : T
  c : T
  d : T
  e : T
  f : T

def Face.read (s : Face Form) (q : Nat → K) : Face K :=
  ⟨s.a.read q,s.b.read q,s.c.read q,s.d.read q,s.e.read q,s.f.read q⟩

abbrev Pt (K : Type) := K × K

structure Side (T : Type) where
  h : T
  len : T
  p : Pt T
  r : Pt T

def Side.weight (e : Side K) := e.h*e.len
def Side.cross (e : Side K) := e.p.1*e.r.2-e.p.2*e.r.1
variable (s : Face K)
def Face.lens : Face K :=
  ⟨s.b+s.f-s.a,s.a+s.c-s.b,s.b+s.d-s.c,s.c+s.e-s.d,s.d+s.f-s.e,s.e+s.a-s.f⟩

def Face.edges : List (Side K) :=
  let p : Pt K := (s.a,-s.f)
  let r : Pt K := (s.a,s.b-s.a)
  let t : Pt K := (s.b-s.c,s.c)
  let u : Pt K := (-s.d,s.c)
  let v : Pt K := (-s.d,s.d-s.e)
  let w : Pt K := (s.f-s.e,-s.f)
  [⟨s.a,s.lens.a,p,r⟩,⟨s.b,s.lens.b,r,t⟩,⟨s.c,s.lens.c,t,u⟩,
   ⟨s.d,s.lens.d,u,v⟩,⟨s.e,s.lens.e,v,w⟩,⟨s.f,s.lens.f,w,p⟩]

def Face.per := (s.a+s.d)+(s.b+s.e)+(s.c+s.f)
def Face.dev : Triple K :=
  ((s.a+s.d)+(s.b+s.e)-2*(s.c+s.f),(s.a+s.d)-(s.b+s.e),s.lens.a-s.lens.d)
def Face.content := total Side.weight s.edges

theorem Face.shoelace : s.content=total Side.cross s.edges := by
  simp only [content,edges,total,Side.cross,Side.weight,lens];grind

theorem Face.length : total Side.len s.edges=s.per := by
  simp only [edges,total,lens,per];grind

theorem Face.localLaw : 6*s.content+normD s.dev=s.per^2 := by
  simp only [content,edges,total,Side.weight,lens,normD,dev,per];grind

theorem Face.per_lin (s : Face Form) (x y : Nat → K) (c : K) :
    (s.read (plus x c y)).per=(s.read x).per+c*(s.read y).per := by
  simp only [per,read,Form.linear];grind

theorem Face.dev_lin (s : Face Form) (x y : Nat → K) (c : K) :
    (s.read (plus x c y)).dev=tadd (s.read x).dev c (s.read y).dev := by
  simp only [dev,lens,read,Form.linear,tadd,Prod.mk.injEq];grind

def good3 (d : Bool) (x : Triple K) := Coeff d x.1 ∧ Coeff d x.2.1 ∧ Coeff d x.2.2

theorem Face.allowed (s : Face Form) {d} {x : Nat → K} (h : ∀i,Coeff d (x i)) :
    Coeff d (s.read x).per ∧ good3 d (s.read x).dev := by
  have a := s.a.allowed h
  have b := s.b.allowed h
  have c := s.c.allowed h
  have u := s.d.allowed h
  have v := s.e.allowed h
  have w := s.f.allowed h
  have two : Coeff d (2:K) := by
    rw [show (2:K)=1+1 by grind];exact .add .one .one
  exact ⟨((a.add u).add (b.add v)).add (c.add w),
    ((a.add u).add (b.add v)).sub (two.mul (c.add w)),(a.add u).sub (b.add v),
    ((b.add w).sub a).sub ((c.add v).sub u)⟩
end Perim08
