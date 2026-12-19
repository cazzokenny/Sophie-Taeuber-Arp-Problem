import Relabel
import Certificates

open Poly Dual69 Fan70 Polygon72 Search74 Turn73 System75
open Batch79 Linear78

namespace Rename79
set_option maxHeartbeats 1300000

abbrev Link := Nat × List Nat

def matchesOne (r k : Nat) (D : List Disk) (A : MapWords) (q : Link) : Bool :=
  match D[q.1]? with
  | some z => Represents r k A z q.2
  | none => false

def checkList (r k : Nat) (D : List Disk) : List MapWords → List Link → Bool
  | [],[] => true
  | A::L,q::qs => matchesOne r k D A q && checkList r k D L qs
  | _,_ => false

def Covered (r k : Nat) (D : List Disk) :=
  ∀A∈candidates r k,∃z∈D,∃π,Represents r k A z π=true

def CoveredList (r k : Nat) (D : List Disk) (L : List MapWords) :=
  ∀A∈L,∃z∈D,∃π,Represents r k A z π=true

variable {r k : Nat} {D : List Disk} {L : List MapWords} {qs : List Link}
variable {s : Int} {ps : List Box}

theorem checkSound (a : checkList r k D L qs=true) : CoveredList r k D L := by
  induction L generalizing qs with
  | nil => intro _ m;contradiction
  | cons B l ih =>
    cases qs with
    | nil => contradiction
    | cons q t =>
      simp only [checkList,Bool.and_eq_true] at a
      obtain ⟨h,j⟩ := a
      intro A i
      rcases List.mem_cons.mp i with rfl|m
      · unfold matchesOne at h
        split at h
        · exact ⟨_,List.mem_of_getElem? (by assumption),_,h⟩
        contradiction
      exact ih j _ m

theorem checkedCover (t : checkList r k D (candidates r k) qs=true) : Covered r k D :=
  checkSound t

theorem screen (j : Floor69.Range k) (g : Dissection s k ps) (b : outerCount s ps=r)
    (p : Covered r k D) : ∃z∈D,∃X∈entire z,Feasible s z.r z.k X := by
  obtain ⟨c,f,n,ys,vs,M,h,m⟩ := Polygon72.disks j g
  have e : n=r := Int.ofNat_inj.mp (m.count.1.trans (h.input.boundary.1.symm.trans b))
  subst n
  obtain ⟨z,mem,π,q⟩ := p _ m.listed
  exact ⟨_,mem,another j g h (asMarking m) q⟩

theorem eliminate (j : Floor69.Range k) (h : Covered r k D)
    (u : ∀z∈D,Direct z) (g : Dissection s k ps) : outerCount s ps≠(r:Int) := by
  intro b
  obtain ⟨z,m,X,a,y⟩ := screen j g b h
  obtain ⟨_,q⟩ := u z m X a
  exact reject ⟨g.side,Or.inl rfl⟩ q y

theorem raiseFloor (j : Floor69.Range k) (h : Covered 4 k D)
    (u : ∀z∈D,Direct z) (g : Dissection s k ps) : 5≤outerCount s ps := by
  have a := eliminate j h u g
  obtain ⟨c,_,m⟩ := Dual69.extract j g
  have := m.ranges.1
  have := m.boundary.1
  omega

#print axioms eliminate
#print axioms raiseFloor
end Rename79
