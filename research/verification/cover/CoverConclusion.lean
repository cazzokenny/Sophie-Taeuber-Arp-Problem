import ChangeOrder
import ExtraLedger

open Poly hiding L R step
open HalfNet hiding start around
open Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
open Ledger81 Window80
namespace Canon92
set_option maxHeartbeats 2600000

/-- The search domain is computed directly. No coverage evidence or
external list of required disks occurs in the premises. -/
theorem exclude {k : Nat} (h : k=7 ∨ k=8) {seeds : List Disk}
    (q : Small k (catalog k seeds)) : ¬Attainable k := by
  rintro ⟨s,ps,g⟩
  obtain ⟨z,m,v,X,i,l,_⟩ := exhaustive (by unfold Floor69.Range;omega) g seeds
  rcases q _ m v _ i with ⟨w,t⟩|y
  · exact Linear78.reject ⟨g.side,Or.inl rfl⟩ t (forget l)
  exact y s g.side l

theorem toLedger {seeds : List Disk}
    (q : Checked (catalog 9 seeds) Orbit87.extra) : ContactOrder.Coverage := by
  intro s ps g j v _ _
  obtain ⟨z,m,w,X,i,l,P,_,o,t,_⟩ := exhaustive (by unfold Floor69.Range;decide) g seeds
  have a : Matches 9 X := by
    rcases q _ m w _ i with ⟨_,h⟩|h|h
    · exact (Window80.valid ⟨by have := g.side;omega,j,v⟩ h (forget l)).elim
    · exact Ledger81.matchesAll _ h
    exact Orbit87.matchesAll _ h
  obtain ⟨u,n,qs,k0,y⟩ := save t (ContactOrder.placed g o).count a
  exact ⟨u,n,qs,Screen.composition o k0,y⟩

theorem nine {seeds : List Disk} (q : Checked (catalog 9 seeds) Orbit87.extra)
    {s : Nat} {ps : List Box} (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) :=
  ContactOrder.fromCoverage (toLedger q) g

theorem emptyRegistry (r k : Nat) :
    group r k []=(domain r k).map (unpackKey r k) := rfl

theorem emptyNine {s : Nat} {ps : List Box}
    (q : Checked (catalog 9 []) Orbit87.extra) (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) := nine q g

#print axioms exclude
#print axioms toLedger
#print axioms nine
#print axioms emptyNine
end Canon92
