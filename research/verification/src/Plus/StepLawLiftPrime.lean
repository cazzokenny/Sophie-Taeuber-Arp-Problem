import Plus.StepLawLargePrime
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1600000
variable {p : Nat} {i j : Int}

theorem atP (hp : IsPrime p) (lp : 11≤p) (k : Small i j) {t : Ticket} (h : t∈deck) :
    Projective p (t.d p) (t.e p) (t.f p) i j ↔ testP (p%24) i j t=true := by
  constructor
  · intro m
    exact forceP hp lp k h ((charts hp (badPrime lp h)).mp m)
  have ⟨u,v,w,s⟩ := shape h
  unfold Small at k
  intro g
  rcases (show t.slot=0 ∨ t.slot=1 ∨ t.slot=2 ∨ t.slot=3 by omega) with r|r|r|r <;>
    simp [Ticket.d,Ticket.e,Ticket.f,attach,r,testP] at g ⊢
  · apply projectAffine hp
    apply toAffine
    refine ⟨0,trivialRoot _ _,?_,?_⟩
    · rw [Int.zero_add];exact realizes hp lp (by unfold Tiny;omega) v g.1
    rw [Int.zero_add];exact realizes hp lp (by unfold Tiny;omega) w g.2
  · apply projectAffine hp
    apply toAffine
    refine ⟨-i,realizes hp lp (by unfold Tiny;omega) u g.1,?_,?_⟩
    · rw [Int.add_left_neg];exact trivialRoot _ _
    rw [show -i+(i+j)=j by omega]
    exact realizes hp lp (by unfold Tiny;omega) w g.2
  · apply projectAffine hp
    apply toAffine
    refine ⟨-(i+j),realizes hp lp (by unfold Tiny;omega) u g.1,?_,?_⟩
    · rw [show -(i+j)+i= -j by omega];exact realizes hp lp (by unfold Tiny;omega) v g.2
    rw [Int.add_left_neg];exact trivialRoot _ _
  apply atOne hp (t:=0) <;> simp only [Int.zero_pow (by decide : 2≠0),Int.mul_zero,Int.add_zero]
  · exact liftPair hp lp u v g.1
  exact liftPair hp lp u w g.2
end Local05
