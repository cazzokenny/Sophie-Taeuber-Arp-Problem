import Plus.RectVertices
import Plus.Rect139
open Poly Contact Peel
namespace Rect
set_option maxHeartbeats 950000
variable {q n : Nat} {a s : Rat} {ts : List Box} {e : Box}
/-- A second occurrence, even when the input is presented with multiplicity. -/
def companion (ts : List Box) (e : Box) :=
  ∃ d, ([e,d].Sublist ts ∨ [d,e].Sublist ts) ∧ e.l=d.l ∧ e.r=d.r ∧ e.h=d.h

theorem countCompanion (w : Square n ts) (p : IsPrime q)
    (h : e∈ts) (out : ¬O q s⁻¹) (fit : small q e.w s)
    (size : count q e.l s ts=2) : companion ts e := by
  have he := keep.mpr ⟨h,inside.center q e.l s,fit⟩
  have g : (kept q e.l s ts).Sublist ts := List.filter_sublist
  have one (d : Box) (z : [e,d].Sublist ts ∨ [d,e].Sublist ts) (hd : d∈ts)
      (a : e.l=d.l) (b : e.r=d.r) : companion ts e := by
    have k : d.w=e.w := by unfold Box.w;rw [a,b]
    refine ⟨d,z,a,b,?_⟩
    have u := w.unit d hd
    have v := w.unit e h
    calc
      _ = e.h*(n*d.w*d.h) := by rw [u];grind
      _ = d.h*(n*e.w*e.h) := by rw [k];grind
      _ = _ := by rw [v];grind
  unfold count at size
  generalize z : kept q e.l s ts=ys at he g size
  match ys with
  | [i,j] =>
    have l := double p w out z
    have d := g.subset
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact one j (.inl g) (d (by simp)) l.1 l.2
    · exact one i (.inr g) (d (by simp)) l.1.symm l.2.symm
  | [] => simp at size
  | [_] => simp at size
  | _::_::_::_ => simp only [List.length_cons] at size;omega

theorem extremeTest (w : Square n ts) (he : e∈ts) (miss : ¬companion ts e) :
    rules 2 0 e.l e.w ts true := by
  intro s nz fit out
  obtain ⟨b,_,v⟩ := w.test twoPrime (skip:=false) (by simp) he s nz fit out
  refine ⟨b,?_,v⟩
  intro _ c
  rw [Nat.zero_add] at c
  exact miss (countCompanion w twoPrime he out fit c)

theorem half (n : Nat) (h : 3≤n) : 2*product true 1 (n-1) = fact (n-1) := by
  have p := productFact 0 (n-1)
  rw [Nat.zero_add,fact,Nat.mul_one,Nat.zero_add] at p
  have a (l i : Nat) (b : 3≤l) : product false l i=product true l i := by
    induction i generalizing l with
    | zero => rfl
    | succ i ih =>
      rw [product,product,ih _ (by omega)]
      simp [price,show l≠2 by omega]
  rw [←p,show n-1=n-3+1+1 by omega]
  simp only [product,price,Bool.false_eq_true,false_and,if_false,if_true,true_and,
    show 1+1=2 by decide,show 2+1=3 by decide,show (1:Nat)≠2 by decide,
    a 3 (n-3) (by decide)]
  grind

/-- Study 18, section 8. The exponent condition is local divisibility
by (n−1)! at 2. No assumption on the other tiles' shapes. -/
theorem extremal (w : Square n ts) (he : e∈ts)
    (ex : small 2 e.w (fact (n-1):Rat)) : companion ts e := by
  by_cases good : companion ts e
  · exact good
  have z := Box.nz (w.correct e he)
  have t := small.refl 2 z
  have b := compression twoPrime w.correct (extremeTest w he good)
    (l:=1) (n:=n-1) (by have := w.lower;have := w.size;omega)
    (by have := atLeastOne he t;omega) z t
  have d := b.trans ex z
  have nz := Rat.natCast_pos.mpr (factPos (n-1))
  have c := congrArg (fun j : Nat => (j:Rat)) (half n w.lower)
  simp only [Rat.natCast_mul] at c
  have div : (2:Nat)^1 ∣ 1 := by
    apply O.divides (k:=2) d _ (by simp)
    rw [←Rat.mul_assoc,c,Rat.mul_inv_cancel _ (by grind)]
    decide
  exact False.elim <| (by decide : ¬(2:Nat)^1∣1) div
#print axioms extremal
end Rect
