import Plus.NarCriterion
open Poly
namespace Narrow
set_option maxHeartbeats 1800000

/-- A necessary record of a recursive lattice cut. Parameter order is fixed
    by the parent axes. Equality of two leaf tags implies congruence. The
    third-direction cut turns its second trapezoid through a half-turn. -/
inductive Cell where
  | box (x y : Int)
  | trap (height long : Int)
  | other (n : Nat)
  deriving DecidableEq

def JunctionAt (A w m : Int) :=
  ∃ s t i j : Int, 0<s ∧ s<w ∧ 0<t ∧ 0<i ∧ 0<j ∧ i+j<m ∧
    (w-s)*t=i*A ∧ s*(s+2*t)=2*j*A
def SlopingAt (A w r m : Int) :=
  ∃ s q i j : Int, 0<s ∧ s<q ∧ q<w ∧ 0<i ∧ 0<j ∧ i+j<m ∧
    s*(2*(r-q)+s)=2*i*A ∧ q^2-s^2=2*j*A
def Parallel (A w r m : Int) :=
  ∃ v i : Int, 0<v ∧ v<w ∧ 0<i ∧ i<m ∧ v*(2*r-v)=2*i*A

/-- At a forbidden split we keep only necessary equations and allow arbitrary
    descendants. This enlargement is used only for nonexistence. -/
inductive Tree (A : Int) : Cell → Int → List Cell → Prop where
  | rect {x y} (a : 0<x) (b : 0<y) (e : x*y=A) : Tree A (.box x y) 1 [.box x y]
  | leaf {w r} (a : 0<w) (b : w<r) (e : w*(2*r-w)=2*A) :
      Tree A (.trap w r) 1 [.trap w r]
  | col {x z y i j ts us} (a : 0<i) (b : 0<j) (c : 0<x) (d : 0<z)
      (e : x*y=i*A) (f : z*y=j*A)
      (g : Tree A (.box x y) i ts) (h : Tree A (.box z y) j us) :
      Tree A (.box (x+z) y) (i+j) (ts++us)
  | row {x y z i j ts us} (a : 0<i) (b : 0<j) (c : 0<y) (d : 0<z)
      (e : x*y=i*A) (f : x*z=j*A)
      (g : Tree A (.box x y) i ts) (h : Tree A (.box x z) j us) :
      Tree A (.box x (y+z)) (i+j) (ts++us)
  | diag {x y w r t i j ts us} (a : 0<i) (b : 0<j) (c : w=x ∨ w=y)
      (d : w≤x) (o : w≤y) (f : r≤x ∨ r≤y) (v : t≤x ∨ t≤y)
      (e : w*(2*r-w)=2*i*A) (u : w*(2*t-w)=2*j*A)
      (g : Tree A (.trap w r) i ts) (h : Tree A (.trap w t) j us) :
      Tree A (.box x y) (i+j) (ts++us)
  | leg {w r d i j ts us} (a : 0<i) (b : 0<j) (c : 0<d)
      (e : w*d=i*A) (f : w*(2*r-w)=2*j*A)
      (g : Tree A (.box w d) i ts) (h : Tree A (.trap w r) j us) :
      Tree A (.trap w (r+d)) (i+j) (ts++us)
  | triangle {c m ts i v} (l : 0<i) (p : i<m) (h : v^2=2*i*A) : Tree A c m ts
  | headY {x y m ts} (h : JunctionAt A x m ∨ JunctionAt A y m) : Tree A (.box x y) m ts
  | turn {w r m ts} (h : JunctionAt A w m ∨ SlopingAt A w r m) : Tree A (.trap w r) m ts
  | base {w r m ts} (h : Parallel A w r m) : Tree A (.trap w r) m ts

theorem twins {x : Cell} {ts us : List Cell} (g : x∈ts) (h : x∈us) : ¬(ts++us).Nodup := by
  induction ts with
  | nil => simp at g
  | cons a l ih =>
    simp only [List.cons_append,List.nodup_cons]
    rcases List.mem_cons.mp g with e|m
    · subst a;exact fun z => z.1 (List.mem_append_right _ h)
    exact fun z => ih m z.2

theorem appendLeft {ts us : List Cell} (h : (ts++us).Nodup) : ts.Nodup := by
  induction ts with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun t => h.1 (List.mem_append_left _ t),ih h.2⟩
theorem appendRight {ts us : List Cell} (h : (ts++us).Nodup) : us.Nodup := by
  induction ts with
  | nil => exact h
  | cons a l ih => exact ih (List.nodup_cons.mp h).2
end Narrow
