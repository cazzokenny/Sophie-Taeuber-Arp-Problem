import Plus.CrownInverse
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
theorem nodup_pull {T U : Type} (f : T → U) (l : List T)
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 (List.mem_map.mpr ⟨a,e,rfl⟩), ih h.2⟩

theorem attached (f : Nat → K) (l : List Nat) :
    total (fun i => f i.val) l.attach = total f l := by
  rw [←sum_map f Subtype.val l.attach,List.attach_map_subtype_val]

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable (a : Atlas) (m : a.fits K)

noncomputable def Atlas.matrix (m : a.fits K) : MatrixData a.Tile K where
  ids := a.net.tiles.attach
  nodup := nodup_pull Subtype.val _ (by rw [List.attach_map_subtype_val];exact a.net.faceOnce)
  full := List.mem_attach _
  A := fun x i => a.dev (a.back m x) i.val
  b := fun x => 6*a.back m x 0
  linear := by
    intro x y c i
    rw [a.back_lin]
    exact (a.face i.val).dev_lin _ _ c
  row := by
    intro x y c
    rw [a.back_lin];simp only [plus];grind
  isometry := by
    intro x
    have e := a.energy m (a.validBack m x)
    rw [←attached _ a.net.tiles,←attached (fun i => (a.per (a.back m x) i)^2) a.net.tiles] at e
    simpa only [a.right m x] using e

theorem sixRat : Coeff true (6:K) := by
  rw [show (6:K)=1+1+1+1+1+1 by grind]
  exact .add (.add (.add (.add (.add .one .one) .one) .one) .one) .one

theorem Atlas.coefficients (x : a.Tile → K) (r : ∀i,Coeff true (x i)) :
    Coeff true ((a.matrix m).b x) ∧ ∀i,good3 true ((a.matrix m).A x i) :=
  ⟨sixRat.mul (a.rational m x r _),fun i =>
    ((a.face i.val).allowed (a.rational m x r)).2⟩

/-- The perimeter isomorphism and its rational isometry in the same
    interface used by the complex-root theorem. -/
theorem Atlas.isometry :
    (∀x : a.Tile → K, a.net.valid (a.back m x) ∧
      (∀i : a.Tile,a.per (a.back m x) i.val=x i) ∧
      (∀q : Nat → K,a.net.valid q → (∀i : a.Tile,a.per q i.val=x i) → q=a.back m x)) ∧
    (∀x y c,a.back m (plus x c y)=plus (a.back m x) c (a.back m y)) ∧
    (∀x, (∀i,Coeff true (x i)) →
      Coeff true ((a.matrix m).b x) ∧ ∀i, good3 true ((a.matrix m).A x i)) ∧
    (∀x,total (fun i => normD ((a.matrix m).A x i)) a.net.tiles.attach+
      ((a.matrix m).b x)^2=total (fun i => (x i)^2) a.net.tiles.attach) :=
  ⟨fun x => ⟨a.validBack m x,a.right m x,fun _ => a.unique m x⟩,
    a.back_lin m,a.coefficients m,(a.matrix m).isometry⟩
end Perim08
