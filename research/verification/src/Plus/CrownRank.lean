import Plus.CrownKernel
open Std Lean.Grind Perim08 Boundary36 Poly.Spectrum LinearProof
namespace Cut08
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J T R : Type} {m n : Nat}
/-- Rank k specified by k independent coordinates on the quotient by
    the null space. No basis in the target is fixed. -/
def Rank (z : (I → Rat) → Prop) (k : Nat) :=
  ∃f : (I → Rat) → Fin k → Rat,
    (∀u v t i,f (plus u t v) i=f u i+t*f v i) ∧
    (∀y,∃u,f u=y) ∧ (∀u,z u ↔ ∀i,f u i=0)

def pack (t : Rat) (u : Fin m → Rat) (v : Fin n → Rat) : Fin (m+n+1) → Rat :=
  Fin.cases t (Fin.addCases u v)

theorem pack_zero (t : Rat) (u : Fin m → Rat) (v : Fin n → Rat) :
    (∀i,pack t u v i=0) ↔ t=0 ∧ (∀i,u i=0) ∧ (∀j,v j=0) := by
  constructor
  · intro h
    refine ⟨h 0,fun i => ?_,fun j => ?_⟩
    · simpa only [pack,Fin.cases_succ,Fin.addCases_left] using h (i.castAdd n).succ
    simpa only [pack,Fin.cases_succ,Fin.addCases_right] using h (Fin.natAdd m j).succ
  rintro ⟨a,b,c⟩ i
  cases i using Fin.cases with
  | zero => exact a
  | succ i =>
    cases i using Fin.addCases <;>
      simp only [pack,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right,b,c]

variable {g : Plan I J T R} {a : Table (Load I J) R}
theorem Fits.rank (h : Fits g a) (r : Rank g.cNull m) (s : Rank g.dNull n) :
    Rank (fun x => ∀i,a.change x i=0) (m+n+1) := by
  obtain ⟨f,l,u,k⟩ := r
  obtain ⟨d,e,v,o⟩ := s
  refine ⟨fun x => pack (x none) (f (left x)) (d (right x)),?_,?_,?_⟩
  · intro x y t i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.addCases with
      | left i =>
        simp only [pack,Fin.cases_succ,Fin.addCases_left]
        exact l (left x) (left y) t i
      | right j =>
        simp only [pack,Fin.cases_succ,Fin.addCases_right]
        exact e (right x) (right y) t j
  · intro y
    obtain ⟨x,b⟩ := u (fun i => y (i.castAdd n).succ)
    obtain ⟨z,c⟩ := v (fun j => y (Fin.natAdd m j).succ)
    refine ⟨combine (y 0) x z,?_⟩
    change pack (y 0) (f x) (d z)=y
    rw [b,c];funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.addCases <;>
        simp only [pack,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right]
  intro x;dsimp only;rw [h.kernel,k,o,pack_zero]
end Cut08
