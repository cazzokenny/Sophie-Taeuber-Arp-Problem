import Plus.StepArmTransfer
import Plus.JoinNecessity
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet Net45
variable {ps qs : List Box} {v : V} {i : D} {cs : List Graph}

theorem runOfBeam (ok : ∀ p∈ps,p.ok) (e : Beam (gate ps) v i) : runs ps v i := by
  intro p m
  apply Classical.byContradiction;intro h
  obtain ⟨a,b⟩ := HalfNet.witness (ok p m) h
  apply e (travel v i (delay p v i)) _ ⟨p,m,b⟩
  generalize delay p v i = z at a ⊢
  rcases (show 0=z ∨ 0<z by omega) with u|u
  · left;subst z;cases i <;> simp [travel]
  right;cases i <;> simp [travel,toward,V.z] <;> omega

theorem beams (ok : ∀ p∈ps,p.ok) (e : ContainsY s ps) : containsY s ps := by
  obtain ⟨v,d,i,b,t,u⟩ := e
  refine ⟨v,by simp only [Deep,hex,V.z,inside] at d ⊢;exact d,?_⟩
  have j := runOfBeam ok b
  have l := runOfBeam ok t
  have r := runOfBeam ok u
  cases i <;> simp only [nxt,rev] at * <;> unfold full reversedY <;> grind

/-- In any perfect prime-count dissection, a full Y has two congruent
    arms which are each partitioned into at least four pieces. -/
theorem arms (hp : IsPrime k) (big : 11≤k) (g : Dissection s k ps) (e : ContainsY s ps) :
    ∃ j,4≤j ∧ 3*j≤k ∧ Two s k ps j := by
  obtain ⟨v,a,h|h⟩ := beams g.valid e
  · exact fromFull (whole g) hp big a h
  exact fromReversed (whole g) hp big a h

theorem noElevenY (g : Dissection s 11 ps) : ¬ContainsY s ps := by
  intro e
  obtain ⟨j,l,r,_⟩ := arms p11 (by decide) g e
  omega

theorem reduction (hp : IsPrime k) (big : 11≤k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    (∃ n,4≤n ∧ 3*n≤k ∧ Two s k ps n) ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) := by
  exact (gridReduction hp big (Join20.equalOfPerfect g) b j a l f).imp_left (arms hp big g)

theorem eleven (g : Dissection s 11 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c :=
  (smallPrimeCases (.inl rfl) (Join20.equalOfPerfect g) b j a l f).resolve_left (noElevenY g)

theorem thirteen (g : Dissection s 13 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    Two s 13 ps 4 ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) := by
  refine (reduction p13 (by decide) g b j a l f).imp_left ?_
  rintro ⟨n,u,v,t⟩
  rwa [show n=4 by omega] at t

theorem seventeen (g : Dissection s 17 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    (Two s 17 ps 4 ∨ Two s 17 ps 5) ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) := by
  refine (reduction p17 (by decide) g b j a l f).imp_left ?_
  rintro ⟨n,u,v,t⟩
  rcases (show n=4 ∨ n=5 by omega) with rfl|rfl
  · exact .inl t
  exact .inr t
#print axioms arms
#print axioms eleven
#print axioms thirteen
#print axioms seventeen

end Arm05
