import Plus.StepLawCards
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 3000000
variable {p : Nat} {a b : Int}

def Comparable (a b : Int) := ¬4∣a ∧ ¬9∣a ∧ Same2 a b ∧ Same3 a b

theorem attached (hp : IsPrime p) (lp : 11≤p) (ha : a∈classes) (m n : Nat) :
    Comparable (attach a m n p) (attach a m n (p%24)) := by
  have ⟨o,z⟩ := unitLaws hp lp
  have v : (24:Int)∣(p:Int)-((p%24:Nat):Int) := by omega
  obtain ⟨k,r⟩ := v
  simp [classes] at ha
  unfold Comparable Same2 Same3 attach
  split
  · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨by omega,by omega,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      (try intro h) <;> apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr <;> omega
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem local23 {i j : Int} (hp : IsPrime p) (lp : 11≤p)
    (k : Small i j) {t : Ticket} (h : t∈deck) :
    let r := p%24
    (Affine 2 (t.d p) (t.e p) (t.f p) i j ∧ Affine 3 (t.d p) (t.e p) (t.f p) i j) ↔
    (scan at2 128 (t.d r) (t.e r) (t.f r) i j=true ∧
     scan at3 9 (t.d r) (t.e r) (t.f r) i j=true) := by
  obtain ⟨u,v,w,_⟩ := shape h
  obtain ⟨u₁,u₂,u₃,u₄⟩ := attached hp lp u t.slot 0
  obtain ⟨v₁,v₂,v₃,v₄⟩ := attached hp lp v t.slot 1
  obtain ⟨w₁,w₂,w₃,w₄⟩ := attached hp lp w t.slot 2
  exact and_congr (binary k u₁ v₁ w₁ u₃ v₃ w₃) (ternary k u₂ v₂ w₂ u₄ v₄ w₄)
end Local05
