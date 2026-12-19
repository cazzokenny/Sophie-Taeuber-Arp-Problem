import LeafClear
import FilteredSearch
open Poly hiding L R step
open HalfNet hiding around
open Net45 Weave Dual69 Fan70 Polygon72 Disk71 Turn73 Search74 Rename79 Flux82
namespace Leaf89
set_option maxHeartbeats 2800000
variable {s : Int} {ps ys : List Box} {c : Graph} {f : V → Box} {vs : List V} {M : V → Word}

theorem impossible (g : Dissection s 7 ps) (a : Complex s 7 ps c f)
    (m : Chart s 7 ps c f 7 ys vs M) (h : c.nodes.length=4) : False := by
  have y := Screening85.survivesFilter (by unfold Floor69.Range;decide) g a m
  have l : (vs.map M).length=4 := by rw [List.length_map,←m.sites.length_eq,h]
  obtain ⟨z,w,π,t⟩ := full _ (List.mem_filter.mpr
    ⟨m.listed,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true l,(List.mem_filter.mp y).2⟩⟩)
  obtain ⟨v,X,i,b,_⟩ := Screening85.realized (by unfold Floor69.Range;decide) g a (asMarking m) t
  have t0 := clear _ w s g.side _ i
  rw [v] at t0
  exact t0 b

theorem fiveNodes (g : Dissection s 7 ps) (d : Data s 7 ps c f) : 5≤c.nodes.length := by
  have h := atLeastFour (by decide) d
  by_cases u : c.nodes.length=4
  · have a := Fan70.complete (by decide) g d
    obtain ⟨p,m,q,n,e⟩ := exterior (by decide) g
    obtain ⟨l,b,us,F,z⟩ := numbered (by decide) g a m (d.ring.links _ m _ n e).1
    obtain ⟨_,_,t,_⟩ := chartAt g a z
    have y : (path p l b).length=7 := by
      have := t.count.1
      have := Blocks84.seven g d u
      omega
    have goal : ∀r, r=7 → ∀xs vs M, Chart s 7 ps c f r xs vs M → False := by
      rintro r rfl _ _ _ m0
      exact impossible g a m0 u
    exact (goal _ y _ _ _ t).elim
  omega

theorem seven (g : Dissection s 7 ps) : ∃c f,Data s 7 ps c f ∧ 5≤c.nodes.length := by
  obtain ⟨_,_,d⟩ := Dual69.extract (by unfold Floor69.Range; decide) g
  exact ⟨_,_,d,fiveNodes g d⟩

open Batch79 Screening85 Rebuild77
def shortList (r : Nat) := (reduced r 7).filter (fun A => decide (5≤A.length))
def CoversSeven (D : List Disk) :=
  ∀r,4≤r → r≤7 → CoveredList r 7 D (shortList r)

theorem reduce {D : List Disk} (p : CoversSeven D) (q : Small 7 D) : ¬Attainable 7 := by
  rintro ⟨s,ps,g⟩
  have j : Floor69.Range 7 := by unfold Floor69.Range;decide
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.seven g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact fiveNodes g a.input
  obtain ⟨z,w,π,t⟩ := p _ m.count.2.1 m.count.2.2 _ (List.mem_filter.mpr
    ⟨survivesFilter j g a m,decide_eq_true l⟩)
  obtain ⟨v,X,i,b,_⟩ := realized j g a (asMarking m) t
  rcases q _ w v _ i with ⟨_,e⟩|e
  · exact Linear78.reject ⟨g.side,Or.inl rfl⟩ e (forget b)
  exact e s g.side b

#print axioms fiveNodes
#print axioms seven
#print axioms reduce
end Leaf89
