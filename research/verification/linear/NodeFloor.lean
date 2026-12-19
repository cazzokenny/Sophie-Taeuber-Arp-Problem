import TreeProof
import LeafProof

open Poly hiding L R step
open HalfNet Net45 Weave Dual69 Polygon72 Screening85 Batch79
namespace NodeFloor90
set_option maxHeartbeats 2900000
variable {s : Int} {k r : Nat} {ps : List Box} {c : Graph} {f : V → Box}

theorem minimum (j : Floor69.Range k) (g : Dissection s k ps)
    (d : Data s k ps c f) : 5≤c.nodes.length := by
  have t : k=7 ∨ k=8 ∨ k=9 := by unfold Floor69.Range at j;omega
  rcases t with rfl|rfl|rfl
  · exact Leaf89.fiveNodes g d
  · exact Tree88.fiveNodes g d
  exact Quads83.fiveNodes g d

/-- Count each positive-length side contact twice, once from each tile. -/
theorem contacts (j : Floor69.Range k) (g : Dissection s k ps) :
    2*((k:Int)+4) ≤ tot ps (degree ps) ∧
      tot ps (degree ps) ≤ 2*(3*(k:Int)-outerCount s ps-3) := by
  obtain ⟨_,_,d⟩ := Dual69.extract j g
  have := minimum j g d
  have := d.edges
  have := d.junctions.1
  have := d.boundary.1
  omega

/-- Equality in the junction budget forces valence three everywhere. -/
theorem trivalent (d : Data s k ps c f) (h : (c.nodes.length:Int)=2*k-c.r-2) :
    ∀v∈c.nodes,valence ps v=3 := by
  let F := fun v => c.deg v*(-1)
  have b : ∀v∈c.nodes,F v≤ -3 := by
    intro v i
    have := d.sizes v i
    unfold F
    omega
  have t : (c.nodes.length:Int)*(-3)≤tot c.nodes F := by
    unfold F
    rw [Flux82.times,Net45.handshake (d.placed.placed _ List.mem_cons_self)]
    have := d.ranges.2.2.2
    omega
  intro v i
  have q := Flux82.saturated b t v i
  unfold F at q
  have := (d.sizes v i).1
  omega

theorem sevenRim (g : Dissection s 7 ps) (d : Data s 7 ps c f)
    (p : outerCount s ps=7) :
    c.nodes.length=5 ∧ tot ps (degree ps)=22 ∧ ∀v∈c.nodes,valence ps v=3 := by
  have := d.boundary.1
  have := d.junctions.1
  have := Leaf89.fiveNodes g d
  have := d.edges
  refine ⟨by omega,by omega,trivalent d ?_⟩
  omega

/-- The bounds give a short list of possible parameters without selecting
an embedding or enumerating lattice coordinates. -/
theorem ranges (j : Floor69.Range k) (g : Dissection s k ps) :
    ∃c f,Data s k ps c f ∧
      5≤c.nodes.length ∧ (c.nodes.length:Int)≤2*k-c.r-2 ∧
      (k=7 → 5≤c.r) ∧
      c.r+tot c.nodes (fun v => max 0 (c.deg v-4))≤2*(c.nodes.length:Int) := by
  obtain ⟨c,f,d⟩ := Dual69.extract j g
  refine ⟨c,f,d,minimum j g d,d.junctions.1,?_,Flux82.refined d⟩
  rintro rfl
  rw [←d.boundary.1]
  exact FourRim79.fiveOuter g

#print axioms minimum
#print axioms contacts
#print axioms sevenRim
#print axioms ranges
end NodeFloor90
