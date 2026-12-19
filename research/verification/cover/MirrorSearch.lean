import ChooseSide
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards

open Canon92 Motion94
variable {D B : List Disk}
def compactList (k : Nat) (base seeds : List Disk) := selected base (catalog k seeds)

theorem fixedList (j : Floor69.Range k) (g : Dissection s k ps)
    (p : ∀r,4≤r → r≤k → CoveredList r k D (Slice91.active r k))
    (less : Sufficient D B) : ∃z∈B,Admits s k ps z := by
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  obtain ⟨z,w,π,h⟩ := p _ m.count.2.1 m.count.2.2 _ (List.mem_filter.mpr
    ⟨survivesFilter j g a m,decide_eq_true l⟩)
  simp only [Represents,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨zs,us,N,c0,h0⟩ := transport g (asMarking m) h.2
  exact choose j g a c0 (z:=z) ⟨h.1.1,h.1.2,h0⟩ (less _ w)

theorem quotient (j : Floor69.Range k) (g : Dissection s k ps) (base seeds : List Disk) :
    ∃z∈compactList k base seeds,Admits s k ps z := by
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  have i : vs.map M∈Slice91.active r k :=
    List.mem_filter.mpr ⟨survivesFilter j g a m,decide_eq_true l⟩
  obtain ⟨z,w,e⟩ := inCatalog m.count.2.2 m.count.2.1 i (inputBound (asMarking m)) seeds
  obtain ⟨zs,us,N,c0,h0⟩ := changeOrder g a (asMarking m) e.2.2
  exact choose j g a c0 (z:=z) ⟨e.1,e.2.1,h0⟩ (safe base (catalog k seeds) _ w)


def covered (D B : List Disk) : Bool :=
  D.all fun z => decide (z∈B) || decide (opposite z∈B)

theorem sufficient (p : covered D B=true) : Sufficient D B := by
  simpa only [covered,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Sufficient] using p

#print axioms quotient
#print axioms fixedList
end Mirror95
