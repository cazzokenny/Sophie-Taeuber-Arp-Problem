import Plus.StepLawLiftPrime
import Plus.StepLawSmallPrimes
import Plus.StepLawCells
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 400000
variable {p : Nat} {i j : Int} {t : Ticket}

def At (q p : Nat) (i j : Int) (t : Ticket) := Projective q (t.d p) (t.e p) (t.f p) i j

theorem necessarySufficient (k : Parameters p i j) (g : t∈deck) :
    keep (p%24) i j t=true ↔ At p p i j t ∧ At 3 p i j t ∧ At 2 p i j t := by
  have ⟨u,v,w,_⟩ := shape g
  have m : Small i j := ⟨k.il,k.ir,k.jl,k.jr⟩
  have ⟨u₁,u₂,u₃,u₄⟩ := attached k.prime k.large u t.slot 0
  have ⟨v₁,v₂,v₃,v₄⟩ := attached k.prime k.large v t.slot 1
  have ⟨w₁,w₂,w₃,w₄⟩ := attached k.prime k.large w t.slot 2
  have key (s : Nat) (h : (s:Int)∣t.a ∨ (s:Int)∣t.b ∨ (s:Int)∣t.c) :
      (s:Int)∣t.d p ∨ (s:Int)∣t.e p ∨ (s:Int)∣t.f p :=
    h.imp (fun z => pushed z _ _ _) (Or.imp (fun z => pushed z _ _ _) (fun z => pushed z _ _ _))
  have l : Branch 2 (t.d p) (t.e p) (t.f p) := ⟨key _ (atLeast g).1,u₁,v₁,w₁⟩
  have r : Branch 3 (t.d p) (t.e p) (t.f p) := ⟨key _ (atLeast g).2,u₂,v₂,w₂⟩
  unfold At
  rw [atP k.prime k.large m g,modThree m r u₄ v₄ w₄,modTwo m l u₃ v₃ w₃]
  simp only [keep,Bool.and_eq_true,and_assoc,Ticket.d,Ticket.e,Ticket.f]

theorem agree {α β : Type} {X : List α} {f g : α → β}
    (h : X.map f=X.map g) {a : α} (w : a∈X) : f a=g a := by
  induction X with
  | nil => simp at w
  | cons b X ih =>
    rw [List.map_cons,List.map_cons,List.cons.injEq] at h
    rcases List.mem_cons.mp w with rfl|u
    · exact h.1
    exact ih h.2 u

theorem tabulated {f g : Nat → Int → Int → Nat} {L : List (List Nat)}
    (a : (residues.map fun r => casesIJ.map fun ij => f r ij.1 ij.2)=L)
    (b : (residues.map fun r => casesIJ.map fun ij => g r ij.1 ij.2)=L)
    (k : Parameters p i j) : f (p%24) i j=g (p%24) i j :=
  agree (agree (Eq.trans a (Eq.symm b)) (residue k.prime k.large)) k.pair

theorem sameTable (k : Parameters p i j) : count (p%24) i j=size (p%24) i j :=
  tabulated (f:=count) (g:=size) localTable allCells k

theorem distinct : (winners (p%24) i j).Nodup := noDup.filter (keep (p%24) i j)
end Local05
