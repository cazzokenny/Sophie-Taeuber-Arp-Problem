import Plus.CutMixed
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (H : Data p s k ps C D)
include H


theorem rigidity (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) (f : StrictCaps C D k) :
    r*s≤(p:Int)*k ∧ ((p:Int)*k=r*s → Layout s k m p ps C D) := by
  by_cases a : (p:Int)*k≤r*s
  · rcases classify H h v a with ⟨e,g⟩|⟨_,e,g⟩|⟨u,g⟩
    · exact ⟨Int.le_of_eq e.symm,fun _ => g⟩
    · exact (excludeMixed H e f g).elim
    subst r;exact (excludeInsert H h f g).elim
  omega

omit H in
/-- Study 20, Theorem B. Orient the unpaired sides horizontally as on
page 4. All lengths are divided by the outer side. The first three
conclusions say that the p-adic order of c is exactly -1. -/
theorem theoremB (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s p ps)
    (e : exceptions ps=[C,D]) (u : unpaired s C D .y)
    (f : StrictCaps C D (lengthDiff C)) (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) :
    ¬O p (imbalance s C) ∧ O p (p*imbalance s C) ∧ ¬tiny p (p*imbalance s C) ∧
    (r:Rat)≤(p:Rat)*imbalance s C ∧
    ((p:Rat)*imbalance s C=(r:Rat) → Layout s (lengthDiff C) m p ps C D) := by
  obtain ⟨H,j⟩ := normalize ⟨hp,lp⟩ g e u
  obtain ⟨a,b,c⟩ := orderOne hp lp g e u
  obtain ⟨y,w⟩ := rigidity H h v f
  have o := Rat.intCast_pos.mpr g.side
  have z := Rat.intCast_le_intCast.mpr y
  rw [Rat.intCast_mul,←j] at z
  refine ⟨a,b,c,Rat.le_of_mul_le_mul_right z o,fun d => w ?_⟩
  apply Rat.intCast_inj.mp;rw [←j,d,Rat.intCast_mul]
end Cut20
