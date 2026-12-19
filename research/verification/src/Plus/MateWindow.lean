import Plus.MateArea
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


open Classical in
noncomputable def mask (P : Nat) (s u x : Int) :=
  if tiny P (spanR s (x-u)) then 0 else x-u

def quiet (P : Nat) (s u a b : Int) :=
  tiny P (spanR s (a-u)) ∧ tiny P (spanR s (b-u))

theorem masked (P : Nat) (s u x : Int) :
    tiny P (spanR s (mask P s u x)-spanR s (x-u)) := by
  unfold mask
  split
  · rename_i h;apply h.neg.change
    unfold spanR;rw [Rat.intCast_zero];grind
  apply (tiny.zero _).change;grind

theorem spanSub (s a b : Int) : spanR s (a-b)=spanR s a-spanR s b := by
  unfold spanR;rw [Rat.intCast_sub];grind

theorem costMask (l : Large (p+2)) (r : ¬quiet (p+2) s u a b)
    (v : tiny (p+2) (rescale p s (x*(b-a))-(N:Rat))) :
    tiny (p+2) (rescale p s (x*(mask (p+2) s u b-mask (p+2) s u a))-(N:Rat)) := by
  by_cases h : tiny (p+2) (spanR s (b-a))
  · have g : ¬tiny (p+2) (spanR s (a-u)) := by
      intro i;apply r
      exact ⟨i,(i.add h).change (by rw [←show b-a+(a-u)=b-u by omega];unfold spanR;rw [Rat.intCast_add];grind)⟩
    have j : ¬tiny (p+2) (spanR s (b-u)) := by
      intro i;apply r
      exact ⟨(i.sub h).change (by rw [←spanSub,show b-u-(b-a)=a-u by omega]),i⟩
    rw [mask,if_neg j,mask,if_neg g,show b-u-(a-u)=b-a by omega]
    exact v
  rw [scaledProduct] at v ⊢
  have z : spanR s (b-a)≠0 := fun e => h (e.symm ▸ tiny.zero _)
  have o : O (p+2) (p*spanR s x) := by
    apply ((v.mod (O.natural _ _)).mul (l.integralInv h)).change
    rw [Rat.mul_assoc _ (spanR s (b-a)),Rat.mul_inv_cancel _ z];grind
  have g := ((masked (p+2) s u b).sub (masked (p+2) s u a)).scale o
  apply (v.add g).change
  rw [spanSub,spanSub,spanSub,spanSub];grind

variable (H : Frame p N s k t ps C D)
include H

theorem maskEnds :
    mask (p+2) s (t-s) (t-s)=0 ∧ mask (p+2) s (t-s) (t+k)=0 := by
  have v := H.grid.side
  have i := Rat.intCast_pos.mpr v
  have a : tiny (p+2) (spanR s (t+k-(t-s))) := by
    refine ⟨_,Rect.less H.twin H.size (show p<p+2 by omega),?_⟩
    have x := Rat.intCast_inj.mpr H.thick
    simp only [Rat.intCast_mul,Rat.intCast_natCast,show ((2:Int):Rat)=2 by decide] at x
    have y := Rat.natCast_pos.mpr H.size
    apply Two20.mulCancel (show (p:Rat)≠0 by grind)
    apply Two20.mulCancel (show (s:Rat)≠0 by grind)
    rw [show t+k-(t-s)=s+k by omega,spanR,Rat.intCast_add,Rat.natCast_add,
        show ((2:Nat):Rat)=2 by decide]
    have r := Rat.inv_mul_cancel (s:Rat) (by grind)
    have q := Rat.inv_mul_cancel (p:Rat) (by grind)
    calc
      _ = ((s:Rat)+k)*(p:Rat)*((s:Rat)⁻¹*s) := by grind
      _ = ((p:Rat)+2)*((p:Rat)⁻¹*p)*s := by rw [r,q];grind
      _ = _ := by grind
  exact ⟨by unfold mask;split <;> omega,if_pos a⟩
end Mate20
