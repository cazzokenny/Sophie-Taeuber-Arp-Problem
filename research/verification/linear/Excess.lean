import JunctionBounds
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70 Polygon72

namespace Flux82
set_option maxHeartbeats 2500000
variable {s : Int} {ps ys : List Box} {c : Graph} {f : V → Box} {vs : List V} {M : V → Word}
variable {k r : Nat}

def high (w : Word) : Int := max 0 ((w.length:Int)-4)
def excess (A : MapWords) := tot A high

/-- The excess over valence four consumes part of the bound on the
number of spokes. The sum ignores valences three and four. -/
theorem refined (d : Data s k ps c f) :
    c.r + tot c.nodes (fun v => max 0 (c.deg v-4)) ≤ 2*(c.nodes.length:Int) := by
  have p := d.placed.placed _ List.mem_cons_self
  have z := d.regular.1
  have q := balance p z.1
  have v : tot c.nodes (fun i => load c i+max 0 (c.deg i-4))≤tot c.nodes (fun _ => 1*2) := by
    apply minTot
    intro i l
    have := localCap p z l (d.placed.angular List.mem_cons_self l)
    omega
  rw [addTot,times c.nodes (fun _ => 1),oneTot] at v
  omega

theorem wordsTotal (a : Complex s k ps c f) (m : Chart s k ps c f r ys vs M) (F : Int → Int) :
    tot (vs.map M) (fun w => F w.length) = tot c.nodes (fun v => F (c.deg v)) := by
  rw [sumPerm m.sites]
  have h : tot (vs.map M) (fun w => F w.length)=tot vs (fun v => F (M v).length) := by
    simp [tot,Function.comp_def]
  rw [h]
  apply changeTot
  intro v i
  rw [countLabels a m (m.sites.symm.subset i)]

theorem bound (a : Complex s k ps c f) (m : Chart s k ps c f r ys vs M) :
    (r:Int)+excess (vs.map M)≤2*(vs.length:Int) := by
  have y := wordsTotal a m (fun n => max 0 (n-4))
  change excess (vs.map M)=_ at y
  rw [y,←m.sites.length_eq,m.count.1]
  exact refined a.input

theorem totalSize (a : Complex s k ps c f) (m : Chart s k ps c f r ys vs M) :
    tot (vs.map M) (fun w => (w.length:Int))=2*((vs.length:Int)+k-1)-r := by
  have t := wordsTotal a m id
  simp only [id_eq] at t
  rw [t,handshake (a.input.placed.placed _ List.mem_cons_self)]
  have := m.sites.length_eq
  have := a.input.ranges.2.2.2
  have := m.count.1
  omega

theorem smallValence (d : Data s k ps c f) (h : c.nodes.length=4) (u : 7≤c.r) :
    ∀v∈c.nodes,c.deg v≤5 := by
  intro v i
  have t := refined d
  have b : tot c.nodes (fun w => tag (v=w)*max 0 (c.deg v-4))≤
      tot c.nodes (fun w => max 0 (c.deg w-4)) := by
    apply minTot
    intro w _
    by_cases e : v=w
    · rw [yes e,Int.one_mul,e]
      exact Int.le_refl _
    rw [no e,Int.zero_mul]
    omega
  rw [times,delta (d.placed.placed _ List.mem_cons_self).nv,yes i,Int.one_mul] at b
  omega
#print axioms bound
#print axioms totalSize
end Flux82
