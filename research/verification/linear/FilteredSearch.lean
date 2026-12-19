import Filters
import FourRim
import NineJunctions
import SmallJunctions
import RecordLedger

open Poly hiding L R step
open HalfNet hiding start around
open Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79
namespace Screening85
set_option maxHeartbeats 3200000
variable {k r : Nat} {s : Int} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {vs : List V} {M : V → Word} {D : List Disk} {z : Disk} {π : List Nat}

theorem fourCase (a : Floor69.Range k) (g : Dissection s k ps)
    (d : Data s k ps c f) (y : c.nodes.length=4) : k<9 ∧ c.r=k := by
  have t : k≠9 := by
    rintro rfl
    have := Quads83.fiveNodes g d
    omega
  have h : k=7 ∨ k=8 := by unfold Floor69.Range at a;omega
  have i := (Blocks84.allOuter h g d y).1
  exact ⟨by omega,d.boundary.1.symm.trans i⟩

theorem survivesFilter (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Chart s k ps c f r ys vs M) :
    vs.map M∈reduced r k := by
  apply List.mem_filter.mpr
  refine ⟨m.listed,?_⟩
  have t := Flux82.atLeastFour j.1 a.input
  have e := m.sites.length_eq
  have v := m.count.1
  rw [useDisk,decide_eq_true_eq,List.length_map]
  refine ⟨?_,by omega,?_,Flux82.bound a m,Flux82.totalSize a m⟩
  · rintro rfl
    have := FourRim79.fiveOuter g
    have := a.input.boundary.1
    omega
  intro h
  obtain ⟨i,x⟩ := fourCase j g a.input (e.trans h)
  exact ⟨i,by omega⟩

/-- In a transported chart the same table simultaneously supplies the
arithmetic feasibility witness, the exact tile positions and all contacts. -/
def Realizes (s : Int) (k : Nat) (ps : List Box) (z : Disk) :=
  z.k=k ∧ ∃X∈entire z,Possible s z.r k X ∧
    ∃P : Positions,P.map Prod.fst=X ∧ SameLayout ps (rebuild s k P) ∧
      Contacts X (rebuild s k P) ∧ trial s z.r k P=true

theorem realized (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Marking s k ps c f r ys vs M)
    (y : Represents r k (vs.map M) z π=true) : Realizes s k ps z := by
  simp only [Represents,Bool.and_eq_true,beq_iff_eq] at y
  obtain ⟨zs,us,N,c0,h0⟩ := transport g m y.2
  obtain ⟨D0,x⟩ := chooseDirs a c0
  have b := modelOf j g a c0 x
  obtain ⟨t,u,l,o⟩ := anyOrder b g z.pin
  have y0 := o us (.refl _)
  rw [←fastEq] at y0
  have perm := List.reverse_perm us
  have k0 := verified b g perm u l
  have v := recoverList b g perm u l
  have s0 := same t b.chart.tiles
  have i := Transfer76.placed b g u l perm.subset
  rw [←v] at s0 i
  have ok : trial s r k (project zs N D0 t us.reverse)=true :=
    (Bool.and_eq_true _ _).mpr ⟨k0,pieceSound g s0⟩
  unfold Realizes
  rw [entire,y.1.1,y.1.2,←h0]
  exact ⟨rfl,_,y0,⟨_,tables _ _ _ _ _,bounded k0,ok,fun _ w => readRows b g perm u l w⟩,
    _,tables _ _ _ _ _,s0,i,ok⟩

theorem search (j : Floor69.Range k) (g : Dissection s k ps) (p : Covers k D) :
    ∃z∈D,Realizes s k ps z := by
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  obtain ⟨_,w,_,v⟩ := p _ m.count.2.1 m.count.2.2 _ (survivesFilter j g a m)
  exact ⟨_,w,realized j g a (asMarking m) v⟩

def Small (k : Nat) (D : List Disk) :=
  ∀z∈D,z.k=k → ∀X∈entire z,(∃p,Linear78.verify 0 z.r k X p=true) ∨
    ∀s : Int,0<s → ¬Possible s z.r k X

theorem smaller (h : k=7 ∨ k=8) (p : Covers k D) (q : Small k D) : ¬Attainable k := by
  rintro ⟨s,ps,g⟩
  obtain ⟨z,m,v,X,i,l,_⟩ := search (by unfold Floor69.Range;omega) g p
  rcases q _ m v _ i with ⟨w,t⟩|y
  · exact Linear78.reject ⟨g.side,Or.inl rfl⟩ t (forget l)
  exact y s g.side l

open Ledger81 Window80

def Checked (D : List Disk) (extra : List Entry) :=
  ∀z∈D,z.k=9 → ∀X∈entire z,
    (∃p,accepted z.r X p=true) ∨ X∈saved.map Entry.X ∨ X∈extra.map Entry.X

theorem coverage {extra : List Entry} (p : Covers 9 D) (q : Checked D extra)
    (e : extra.all check=true) : ContactOrder.Coverage := by
  intro s ps g j v _ _
  obtain ⟨z,m,w,X,i,l,P,_,o,t,_⟩ := search (by unfold Floor69.Range;decide) g p
  have a : Matches 9 X := by
    rcases q _ m w _ i with ⟨_,h⟩|h|h
    · exact (Window80.valid ⟨by have := g.side;omega,j,v⟩ h (forget l)).elim
    · exact matchesAll _ h
    exact every e _ h
  obtain ⟨u,n,qs,k0,y⟩ := save t (ContactOrder.placed g o).count a
  exact ⟨u,n,qs,Screen.composition o k0,y⟩

theorem nine {extra : List Entry} (p : Covers 9 D) (q : Checked D extra)
    (e : extra.all check=true) {s : Nat} (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) :=
  ContactOrder.fromCoverage (coverage p q e) g

#print axioms survivesFilter
#print axioms realized
#print axioms search
#print axioms smaller
#print axioms nine
end Screening85
