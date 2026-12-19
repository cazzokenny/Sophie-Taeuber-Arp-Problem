import SevenCover
import K7D036
import K7D037
import K7D038
import K7D039
import K7D040

open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79

namespace FourRim79
set_option maxHeartbeats 2400000
variable {s : Int} {ps : List Box}

/-- All tables in all five representatives are excluded for every positive side. -/
theorem allClear : ∀z∈seven,Direct z := by
  intro z m
  simp only [seven,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Cases79.K7D036.clear
  · exact Cases79.K7D037.clear
  · exact Cases79.K7D038.clear
  · exact Cases79.K7D039.clear
  · exact Cases79.K7D040.clear

/-- Outer tiles include tiles meeting the original boundary at a point. -/
theorem fiveOuter (g : Dissection s 7 ps) : 5≤outerCount s ps :=
  Rename79.raiseFloor (by unfold Floor69.Range; decide) cover allClear g

theorem twoInner (g : Dissection s 7 ps) : innerCount s ps≤2 := by
  obtain ⟨c,_,m⟩ := Dual69.extract (by unfold Floor69.Range; decide) g
  have := fiveOuter g
  have := m.boundary.1
  have := m.boundary.2
  have := m.ranges.2.2.1
  omega

theorem sevenJunctions (g : Dissection s 7 ps) {c : Graph} {f : V → Box}
    (d : Dual69.Data s 7 ps c f) : c.nodes.length≤7 := by
  have := fiveOuter g
  have := d.boundary.1
  have := d.junctions.1
  omega

/-- The remainder uses the tighter integer reconstruction test. -/
theorem residual (g : Dissection s 7 ps) :
    ∃r,5≤r ∧ r≤7 ∧ ∃ws∈Polygon72.candidates r 7,∀w,List.Perm w ws → ∀pin : Arc,
      ∃X∈fast r 7 pin w,Possible s r 7 X ∧
        ∃P : Positions,P.map Prod.fst=X ∧ SameLayout ps (rebuild s 7 P) ∧
          Contacts X (rebuild s 7 P) ∧ trial s r 7 P=true := by
  obtain ⟨c,f,r,ys,vs,M,D0,b,z,h⟩ := exhaustive (by unfold Floor69.Range; decide) g
  have bound : 5≤r := by
    have := fiveOuter g
    have := b.chart.count.1
    have := b.raw.input.boundary.1
    omega
  refine ⟨r,bound,b.chart.count.2.2,_,z,?_⟩
  intro w l pin
  obtain ⟨xs,e,rfl⟩ := reorderMap l
  obtain ⟨t,u,j,o⟩ := h pin
  have y := o xs e
  rw [←fastEq] at y
  have a := (List.reverse_perm xs).trans e
  have k0 := verified b g a u j
  have v := recoverList b g a u j
  have s0 := same t b.chart.tiles
  have i := Transfer76.placed b g u j a.subset
  rw [←v] at s0 i
  have ok : trial s r 7 (project ys M D0 t xs.reverse)=true :=
    (Bool.and_eq_true _ _).mpr ⟨k0,pieceSound g s0⟩
  refine ⟨_,y,⟨_,tables _ _ _ _ _,bounded k0,ok,fun _ b0 => readRows b g a u j b0⟩,?_⟩
  exact ⟨_,tables _ _ _ _ _,s0,i,ok⟩

theorem enough (h : ∀s : Int,0<s → ∀r,5≤r → r≤7 → ∀ws∈Polygon72.candidates r 7,
    ∃w,List.Perm w ws ∧ ∃pin : Arc,∀X∈fast r 7 pin w,¬Possible s r 7 X) :
    ¬Attainable 7 := by
  rintro ⟨s,ps,g⟩
  obtain ⟨r,l,b,w,z,f⟩ := residual g
  obtain ⟨ws,e,pin,n⟩ := h _ g.side _ l b _ z
  obtain ⟨_,m,x,_⟩ := f _ e pin
  exact n _ m x

#print axioms fiveOuter
#print axioms twoInner
#print axioms sevenJunctions
#print axioms residual
#print axioms enough
end FourRim79
