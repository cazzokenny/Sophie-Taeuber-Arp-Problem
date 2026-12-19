import JunctionBounds
import QuadParity
import Certificates
open Poly hiding L R step
open HalfNet hiding around
open Net45 Weave Dual69 Fan70 Polygon72 Disk71 Turn73 Search74 Rename79
open Flux82 Cases79.K9D517

namespace Quads83
set_option maxHeartbeats 2800000
variable {s : Int} {ps ys : List Box} {c : Graph} {f : V → Box} {vs : List V} {M : V → Word}

theorem hasLabel (g : Dissection s 9 ps) (a : Complex s 9 ps c f)
    (m : Chart s 9 ps c f 8 ys vs M) {i : Nat} (j : i<9) : ∃p∈ps,pos ys p=i := by
  have n : i<ys.length := by rw [←m.tiles.length_eq,g.count];exact j
  have t := List.getElem?_eq_getElem n
  exact ⟨_,m.tiles.mem_iff.mpr (List.mem_of_getElem? t),
    number (m.tiles.nodup_iff.mp a.input.placed.toDivision.nodup) t⟩

/-- Both appearances of each contact have the same physical endpoints.
The reversal of a rim dart is necessarily at an interior junction. -/
theorem allRim (g : Dissection s 9 ps) (a : Complex s 9 ps c f)
    (m : Chart s 9 ps c f 8 ys vs M) (i : Nat) (j : i<8) :
    ∃w∈vs.map M,around w i (next i) := by
  obtain ⟨p,l,y⟩ := hasLabel g a m (show i<9 by omega)
  have b : next i<8 := Nat.mod_lt _ (by decide)
  obtain ⟨q,n,u⟩ := hasLabel g a m (show next i<9 by omega)
  have x : Next s q p := (m.onRim _ l _ n).mpr ⟨y.symm ▸ j,by rw [u,y];rfl⟩
  have z : Face70.Dart s c q p none := ⟨True.intro,x⟩
  obtain ⟨_,_,w,_⟩ := Face70.mark a.input.placed z
  obtain ⟨t,r,d,e,h⟩ := Face70.bothFaces a.input.placed n l (Face70.endsOf w).2.2
  have eq := Face70.unique a.input.placed n l d z
  cases r with
  | none => exact (h eq).elim
  | some v =>
    have l0 : v∈c.nodes := e.1
    refine ⟨_,List.mem_map_of_mem (m.sites.subset l0),?_⟩
    rw [←u,←y]
    exact (m.side _ l0 _ l _ n).mpr e.2

theorem allQuads (a : Complex s 9 ps c f) (m : Chart s 9 ps c f 8 ys vs M)
    (h : c.nodes.length=4) : ∀w∈vs.map M,shaped w := by
  obtain ⟨p,t,b,u⟩ := m.order 8 (by decide) (by decide)
  intro w z
  obtain ⟨v,i,rfl⟩ := List.mem_map.mp z
  have n := m.sites.symm.subset i
  have e := (nineCase a.input h).2.2.2 _ n
  have y := countLabels a m n
  exact ⟨(m.regular _ n).1,by omega,u ▸ (m.form.occurs _ n _ t).mpr (coreEverywhere a h t b _ n)⟩

theorem impossible (g : Dissection s 9 ps) (a : Complex s 9 ps c f)
    (m : Chart s 9 ps c f 8 ys vs M) (h : c.nodes.length=4) : False := by
  have n : (vs.map M).length=4 := by rw [List.length_map,←m.sites.length_eq,h]
  obtain ⟨π,u⟩ := normal n (allQuads a m h) (allRim g a m)
  obtain ⟨X,t,y⟩ := another (by unfold Floor69.Range;decide) g a (asMarking m) u
  obtain ⟨_,q⟩ := Cases79.K9D517.clear _ t
  exact Linear78.reject ⟨g.side,Or.inl rfl⟩ q y

theorem fiveNodes (g : Dissection s 9 ps) (d : Data s 9 ps c f) : 5≤c.nodes.length := by
  have h := atLeastFour (by decide) d
  by_cases u : c.nodes.length=4
  · have a := Fan70.complete (by decide) g d
    obtain ⟨p,m,q,n,e⟩ := exterior (by decide) g
    obtain ⟨l,b,us,F,z⟩ := numbered (by decide) g a m (d.ring.links _ m _ n e).1
    obtain ⟨_,_,t,_⟩ := chartAt g a z
    have y : (path p l b).length=8 := by
      have := t.count.1
      have := (nineCase d u).1
      omega
    have goal : ∀r, r=8 → ∀xs vs M, Chart s 9 ps c f r xs vs M → False := by
      rintro r rfl _ _ _ m0
      exact impossible g a m0 u
    exact (goal _ y _ _ _ t).elim
  omega

theorem nine (g : Dissection s 9 ps) : ∃c f,Data s 9 ps c f ∧ 5≤c.nodes.length := by
  obtain ⟨_,_,d⟩ := Dual69.extract (by unfold Floor69.Range; decide) g
  exact ⟨_,_,d,fiveNodes g d⟩
#print axioms fiveNodes
#print axioms nine
end Quads83
