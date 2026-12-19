import Turning

open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Flux82
set_option maxHeartbeats 3200000
variable {c : Graph} {p : Box} {v w : V} {i j : D} {e : Net45.Edge}
noncomputable section

/-- A straight continuation to the frame contributes one. The reverse
continuation is subtracted, so a through line cancels at the junction. -/
def signed (c : Graph) (v : V) (i : D) :=
  tag (Full c i v)-tag (Full c (rev i) v)
def flow (c : Graph) (v : V) (i : D) := tag (c.wall v i)*signed c v i
def load (c : Graph) (v : V) := tot dirs (flow c v)
def ends (F : V → D → Int) (e : Net45.Edge) (v : V) :=
  tag (e.a=v)*F e.a e.dir + tag (e.b=v)*F e.b (rev e.dir)
def pair (c : Graph) (v : V) (i : D) := flow c v i + flow c v (rev i)

theorem singleAxis (c : Graph) (v : V) (i : D) :
    pair c v i≤1 ∧
      pair c v i+tag (c.wall v i)+tag (c.wall v (rev i))≤2 ∧
      (c.wall v i → ¬Full c i v → pair c v i≤0) := by
  simp only [pair,flow,signed,flipDir]
  by_cases a : c.wall v i <;> by_cases b : c.wall v (rev i) <;>
    simp only [a,b,tag,if_true,if_false,Int.zero_mul,Int.one_mul] <;> grind

theorem localCap (g : Placed p c) (t : Clean c) (z : v∈c.nodes) (k : star (c.wall v)) :
    load c v≤2 ∧ load c v+c.deg v≤6 := by
  have a := singleAxis c v E
  have b := singleAxis c v N
  have d := singleAxis c v L
  obtain ⟨i,_,l,_,u⟩ := unfinished g t z k
  have x := (singleAxis c v i).2.2 (Graph.hereLink l) u
  rw [Net45.degree g z]
  simp only [load,dirs,consTot,nilTot,pair,rev] at a b d ⊢
  cases i <;> simp only [pair,rev] at x <;> omega

theorem times {α : Type} (l : List α) (f : α → Int) (a : Int) :
    tot l (fun i => f i*a)=tot l f*a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [consTot,ih,Int.add_mul]

theorem entry (g : Placed p c) (m : v∈c.nodes) (n : e∈c.edges) (F : V → D → Int) :
    tot dirs (fun d => tag (e.onRay v d)*F v d)=ends F e v := by
  have u := away (g.ok _ n).2
  have ne : ¬e.mid v := fun j => (g.openSeg _ n _ j).2 m
  unfold ends
  have eq (a : D) : tot dirs (fun d => tag (a=d)*F v d)=F v a := by
    have q : tot dirs (fun d => tag (a=d)*F v d)=tot dirs (fun d => tag (a=d)*F v a) := by
      apply changeTot
      intro d _
      by_cases y : a=d
      · rw [y]
      rw [no y,Int.zero_mul,Int.zero_mul]
    rw [q,times,delta ds,yes (allD a),Int.one_mul]
  by_cases a : e.a=v
  · have b : e.b≠v := by grind
    rw [yes a,no b,Int.zero_mul,Int.add_zero,Int.one_mul,a]
    rw [←eq e.dir]
    apply changeTot
    intro d _
    rw [show e.onRay v d ↔ e.dir=d by unfold Edge.onRay Edge.port; grind]
  by_cases b : e.b=v
  · rw [yes b,no a,Int.zero_mul,Int.zero_add,Int.one_mul,b]
    rw [←eq (rev e.dir)]
    apply changeTot
    intro d _
    rw [show e.onRay v d ↔ rev e.dir=d by unfold Edge.onRay Edge.port; grind]
  rw [no a,no b,Int.zero_mul,Int.zero_mul,Int.add_zero,←zeroTot dirs]
  apply changeTot
  intro d _
  rw [no (show ¬e.onRay v d by unfold Edge.onRay Edge.port; grind),Int.zero_mul]

theorem ports (g : Placed p c) (m : v∈c.nodes) :
    load c v=tot c.edges (fun e => ends (signed c) e v) := by
  rw [changeTot (fun e n => (entry g m n (signed c)).symm),swapTot]
  apply changeTot
  intro i _
  rw [times,once g.ne _ (fun _ u _ t => g.simple _ u _ t _ _)]
  rfl

theorem across (l : c.link v i w) : 0≤signed c v i+signed c w (rev i) := by
  have h : Full c i w → Full c i v := fun b => .more l b
  have k : Full c (rev i) v → Full c (rev i) w := fun b => .more (Graph.turnLink l) b
  simp only [signed,flipDir]
  unfold tag
  grind

theorem spoke (h : Chordless c) (m : v∈c.nodes) (l : c.link v i w) (b : w∉c.nodes) :
    signed c v i=1 := by
  have f : Full c i v := .finish l b
  rw [signed,yes f,no (h v m i f),Int.sub_zero]

theorem contribution (g : Placed p c) (h : Chordless c) (n : e∈c.edges) :
    tag (¬c.inner e)≤tot c.nodes (ends (signed c) e) := by
  have l : c.link e.a e.dir e.b := ⟨_,n,.inl ⟨rfl,rfl,rfl⟩⟩
  have z := g.anchor _ n
  unfold ends
  rw [addTot,times,times,delta g.nv,delta g.nv]
  by_cases a : e.a∈c.nodes
  · by_cases b : e.b∈c.nodes
    · rw [yes a,yes b,no (show ¬¬c.inner e from fun t => t ⟨a,b⟩),Int.one_mul,Int.one_mul]
      exact across l
    rw [yes a,no b,spoke h a l b,yes (show ¬c.inner e from fun i => b i.2)]
    simp
  have b := z.resolve_left a
  rw [no a,yes b,spoke h b (Graph.turnLink l) a,yes (show ¬c.inner e from fun i => a i.1)]
  simp

theorem balance (g : Placed p c) (h : Chordless c) : c.r≤tot c.nodes (load c) := by
  rw [changeTot (fun _ z => ports g z),swapTot]
  exact minTot fun _ n => contribution g h n

theorem cap (g : Placed p c) (t : Clean c) (a : ∀v∈c.nodes,star (c.wall v)) :
    c.r≤2*(c.nodes.length:Int) ∧ c.e+c.r≤3*(c.nodes.length:Int) := by
  have b := balance g t.1
  have q : tot c.nodes (load c)≤tot c.nodes (fun _ => 1*2) :=
    minTot fun _ z => (localCap g t z (a _ z)).1
  have u : tot c.nodes (fun v => load c v+c.deg v)≤tot c.nodes (fun _ => 1*6) :=
    minTot fun _ z => (localCap g t z (a _ z)).2
  rw [times c.nodes (fun _ => 1),oneTot] at q
  rw [addTot,handshake g,times c.nodes (fun _ => 1),oneTot] at u
  omega
end
#print axioms cap
end Flux82
