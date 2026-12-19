import Plus.MintyLine
open Std Lean.Grind Orientation.Four
namespace Frames39.Minty
open Slice
set_option maxHeartbeats 1450000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def affine (f : (I → K) → K) :=
  ∀ x y t,f (move x y t)=f x+t*(f y-f (fun _ => 0))
open Classical in
noncomputable def axis (K : Type) [Field K] (i : I) := fun j => if j=i then (1:K) else 0
noncomputable def coeff (f : (I → K) → K) (i : I) := f (axis K i)-f (fun _ => 0)
def supported (L : List I) (f : (I → K) → K) := ∀ i,i∉L → coeff f i=0
structure Cone (P : ((I → K) → K) → Prop) (B : K) : Prop where
  linear : ∀ f,P f → affine f
  below : ∀ i,P (fun x => -x i-B)
  above : ∀ i,P (fun x => x i-B)
  add : ∀ f g a b,P f → P g → 0<a → 0<b → P (fun x => a*f x+b*g x)
  possible : ∀ f,P f → ∃ x,f x≤0

theorem flatValue (f : (I → K) → K) (h : affine f) (z : supported [] f)
    (L : List I) (x : I → K) (k : ∀ i,i∉L → x i=0) :
    f x=f (fun _ => 0) := by
  classical
  induction L generalizing x with
  | nil => rw [show x=(fun _ => 0) by funext i;exact k i (by simp)]
  | cons i l ih =>
    let y := fun j => if j=i then 0 else x j
    have a : x=move y (axis K i) (x i) := by
      funext j;unfold y move axis;split <;> grind
    have p := ih y (by
      intro j hj;unfold y;split
      · rfl
      · rename_i b;exact k j (by simp [b,hj]))
    have r := h y (axis K i) (x i)
    have g := z i (by simp);unfold coeff at g;rw [←a] at r;grind

theorem feasible (lub : completeOrder K) {P : ((I → K) → K) → Prop} {B : K}
    (w : Cone P B) (all : List I) (full : ∀ i,i∈all) (L : List I) :
    ∃ x,∀ f,P f → supported L f → f x≤0 := by
  classical
  induction L with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    intro f p z
    obtain ⟨y,k⟩ := w.possible f p
    rw [←flatValue f (w.linear f p) z all y (fun i b => False.elim (b (full i)))]
    exact k
  | cons i l ih =>
    obtain ⟨x,h⟩ := ih
    let Q := fun f => P f ∧ supported (i::l) f
    have a : ∃ f,Q f ∧ coeff f i<0 := by
      refine ⟨_,⟨w.below i,?_⟩,?_⟩
      · intro j b
        have r : i≠j := by grind
        simp only [coeff,axis,if_neg r];grind
      · simp only [coeff,axis,if_pos];grind
    have b : ∃ f,Q f ∧ 0<coeff f i := by
      refine ⟨_,⟨w.above i,?_⟩,?_⟩
      · intro j b
        have r : i≠j := by grind
        simp only [coeff,axis,if_neg r];grind
      · simp only [coeff,axis,if_pos];grind
    have zero (f : (I → K) → K) (pf : Q f) (v : coeff f i=0) : f x≤0 := by
      apply h f pf.1
      intro j hj
      by_cases e : j=i
      · rw [e];exact v
      exact pf.2 j (by simp [e,hj])
    have cross (f g : (I → K) → K) (pf : Q f) (pg : Q g) (u : coeff f i<0)
        (v : 0<coeff g i) : coeff g i*f x-coeff f i*g x≤0 := by
      have c := w.add _ _ (coeff g i) (-coeff f i) pf.1 pg.1 v (by grind)
      have d : supported l (fun y => coeff g i*f y+ -coeff f i*g y) := by
        intro j hj
        by_cases e : j=i
        · subst j;unfold coeff;grind
        have jf := pf.2 j (by simp [e,hj])
        have jg := pg.2 j (by simp [e,hj])
        unfold coeff at *;grind
      have := h _ c d;grind
    obtain ⟨t,k⟩ := line lub Q (fun f => coeff f i) (fun f => f x) a b zero cross
    refine ⟨move x (axis K i) t,?_⟩
    intro f p z;rw [w.linear f p];exact k f ⟨p,z⟩
#print axioms feasible
end Frames39.Minty
