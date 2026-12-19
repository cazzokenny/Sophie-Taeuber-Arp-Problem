import Plus.CrownTransfer
open Std Lean.Grind Perim08 Boundary36 Poly.Spectrum LinearProof
namespace Cut08
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
/-- The determinant second variation on an area-stationary face. -/
def stationary (x v : Face Rat) :=
  0<x.content ∧ x.per*v.per=dotD x.dev v.dev

def still (v : Face Rat) := v.lens.a=0 ∧ v.lens.b=0 ∧ v.lens.c=0 ∧
  v.lens.d=0 ∧ v.lens.e=0 ∧ v.lens.f=0

theorem tangent_zero {x v : Face Rat} (h : stationary x v) (l : 0≤v.content) :
    v.per=0 := by
  obtain ⟨a,b⟩ := h
  have p := x.localLaw
  have q := v.localLaw
  have m := csD x.dev v.dev
  rw [←b,show (x.per*v.per)^2=x.per^2*v.per^2 by grind] at m
  have k := OrderedRing.mul_le_mul_of_nonneg_left
    (show normD v.dev≤v.per^2 by grind) (posD x.dev)
  apply Classical.byContradiction;intro n
  have t := OrderedRing.mul_lt_mul_of_pos_right
    (show normD x.dev<x.per^2 by grind) (OrderedRing.sq_pos n)
  grind

theorem tangent {x v : Face Rat} (h : stationary x v) :
    v.content≤0 ∧ (0≤v.content → still v) := by
  have q := v.localLaw
  have p := posD v.dev
  constructor
  · apply Classical.byContradiction;intro u
    rw [tangent_zero h (by grind)] at q;rw [show (0:Rat)^2=0 by decide] at q;grind
  intro m
  have e := tangent_zero h m
  exact v.flat e (by rw [e] at q;rw [show (0:Rat)^2=0 by decide] at q;grind)

variable {T : Type}
def frozen (l : List T) (v : T → Face Rat) := ∀i∈l,still (v i)
def mass (l : List T) (v : T → Face Rat) := total (fun i => (v i).content) l

theorem unpaid (l : List T) (x v : T → Face Rat) (h : ∀i∈l,stationary (x i) (v i)) :
    mass l v≤0 ∧ (0≤mass l v → frozen l v) := by
  have t (i) (m : i∈l) := (tangent (h i m)).1
  constructor
  · have e := Poly.Spectrum.compare (fun i => (v i).content) (fun _ => 0) l t
    rw [sum_constant] at e;exact e
  intro u i m
  exact (tangent (h i m)).2 (sharp (fun j => (v j).content) (fun _ => 0) l t
    (by rw [sum_constant];exact u) i m)
end Cut08
