import SpokeBalance
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Disk71
namespace Flux82
set_option maxHeartbeats 2200000
variable {c : Graph} {p : Box} {v : V} {s : Int} {ps : List Box} {k : Nat} {f : V → Box}

theorem saturated {α : Type} {l : List α} {F : α → Int} {n : Int}
    (b : ∀x∈l,F x≤n) (q : (l.length:Int)*n≤tot l F) : ∀x∈l,F x=n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at b ⊢
    have u : tot l F≤tot l (fun _ => 1*n) := minTot fun x m => by simpa using b.2 x m
    rw [times l (fun _ => 1),oneTot] at u
    rw [consTot,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at q
    exact ⟨by omega,ih b.2 (by omega)⟩

theorem limits (d : Data s k ps c f) :
    c.r≤2*(c.nodes.length:Int) ∧ c.e+c.r≤3*(c.nodes.length:Int) :=
  cap (d.placed.placed _ List.mem_cons_self) d.regular.1
    (fun _ i => d.placed.angular List.mem_cons_self i)

/-- A graph on three nodes with no triangle has at most two internal
edges. Spoke balance would then give at most six tiles. -/
theorem atLeastFour (u : 7≤k) (d : Data s k ps c f) : 4≤c.nodes.length := by
  have r := d.ranges.2.2.2
  have b := limits d
  by_cases q : c.nodes.length=3
  · obtain ⟨_,_,_,_,_,_,_,h⟩ :=
      pathEdges (d.placed.placed _ List.mem_cons_self) d.regular.2 q (by omega)
    omega
  omega

theorem nineCase (d : Data s 9 ps c f) (h : c.nodes.length=4) :
    c.r=8 ∧ c.e=4 ∧ c.g=1 ∧ ∀v∈c.nodes,c.deg v=4 := by
  have r := d.ranges.2.2.2
  have b := limits d
  have g := d.placed.placed _ List.mem_cons_self
  have z := d.regular.1
  obtain ⟨_,_,_,_,_,e,_⟩ := dense4 g d.regular.2 h (by omega)
  have a := d.ranges.2.2.1
  have q := balance g z.1
  have cap0 := fun v (i : v∈c.nodes) => localCap g z i (d.placed.angular List.mem_cons_self i)
  have t := saturated (l:=c.nodes) (F:=load c) (n:=2) (fun _ i => (cap0 _ i).1) (by omega)
  refine ⟨by omega,e,by omega,saturated ?_ ?_⟩
  · intro v m
    have := t v m
    have := (cap0 _ m).2
    omega
  rw [handshake g]
  omega

/-- Each vertex of a four-vertex graph is incident with the unique
core tile in this nine-tile case. -/
theorem coreEverywhere (a : Complex s 9 ps c f) (h : c.nodes.length=4)
    (m : p∈ps) (b : Core s p) : ∀v∈c.nodes,touch p v := by
  have z := innerSites a m b
  have j := saturated (l:=c.nodes) (F:=fun v => tag (touch p v)) (n:=1)
    (fun _ _ => (boundsTag _).2) (by omega)
  intro v i
  by_cases t : touch p v
  · exact t
  have := j v i
  change tag (touch p v)=1 at this
  rw [no t] at this
  contradiction

variable {ys : List Box} {M : V → Word}
theorem countLabels {r : Nat} {vs : List V} (a : Complex s k ps c f)
    (m : Chart s k ps c f r ys vs M) (i : v∈c.nodes) : ((M v).length:Int)=c.deg v := by
  have n := a.input.placed.toDivision.nodup
  obtain ⟨l,b,o,u⟩ := m.form.localWord _ i
  have w : valence ps v=(path (f v) l b).length := by
    rw [valence,←deltaSum (m:=path (f v) l b) n (fun p => p) (fun _ j => o.good.sub j)]
    apply changeTot
    intro x j
    rw [← Wheel.members (a.loops _ i) o j]
    have t := Net45.delta o.good.nd x
    simpa only [eq_comm (a:=x)] using t.symm
  rw [u,←(normalizePerm (spelling ys (f v) l b)).length_eq,spelling,List.length_map,
    ←w,(a.input.sizes _ i).1]

#print axioms atLeastFour
#print axioms nineCase
end Flux82
