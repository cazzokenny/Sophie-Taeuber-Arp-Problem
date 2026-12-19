import MirrorChart
import AsymmetricSearch

open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards

open Motion94 Canon92
variable {z : Disk} {D : List Disk}

theorem other (z : Disk) : words (opposite z)=(words z).map (row z.r) := rfl

theorem turnOver (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Marking s k ps c f r ys vs M)
    (y : z.r=r ∧ z.k=k ∧ vs.map M=words z) : Admits s k ps (opposite z) := by
  have e := reflect g
  obtain ⟨b,h,_,_,_,_,u,_⟩ := Polygon72.disks j e
  have t := mark g a m u
  have p : (vs.map rv).map (reflected r M)=words (opposite z) := by
    rw [rowMap,y.2.2,other,y.1]
  obtain ⟨l,X,i,n,z0,P,v,x,b0,w⟩ := realize j e u t (z:=opposite z) ⟨y.1,y.2.1,p⟩
  have same0 : SameLayout ps (ps.map flipB) := same 0 (.refl _)
  exact ⟨l,X,i,n,z0,P,v,Screen.composition same0 x,b0,w⟩

/-- Switching is allowed only with an explicit target. -/
def Sufficient (D R : List Disk) :=
  ∀z∈D,z∈R ∨ opposite z∈R

theorem safe (base D : List Disk) : Sufficient D (selected base D) := by
  intro z t
  by_cases h : keep base D z=true
  · exact .inl (List.mem_filter.mpr ⟨t,h⟩)
  have v : opposite z∈base ∧ opposite z∈D := by
    unfold keep at h
    simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
      decide_eq_true_eq,decide_eq_false_iff_not] at h
    grind
  exact .inr (List.mem_filter.mpr ⟨v.2,by simp [keep,v.1]⟩)

theorem choose {R : List Disk} (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Marking s k ps c f r ys vs M)
    (y : z.r=r ∧ z.k=k ∧ vs.map M=words z) (h : z∈R ∨ opposite z∈R) :
    ∃w∈R,Admits s k ps w := by
  rcases h with h|h
  · exact ⟨z,h,realize j g a m y⟩
  exact ⟨_,h,turnOver j g a m y⟩

#print axioms turnOver
#print axioms safe
end Mirror95
