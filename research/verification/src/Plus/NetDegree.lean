import Plus.NetFlux
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {s : Edge} {α : Type} {l : List α}
noncomputable def Graph.e (c : Graph) := tot c.edges (fun s => tag (c.inner s))
noncomputable def Graph.r (c : Graph) := tot c.edges (fun s => tag (¬c.inner s))
noncomputable def Graph.g (c : Graph) := c.e-c.nodes.length+1
noncomputable def Graph.deg (c : Graph) (v : V) :=
  tot c.edges (fun s => tag (s.a=v)+tag (s.b=v))
def dirs : List D := [E,N,L,W,S,R]
theorem ds : dirs.Nodup := by decide
theorem allD (d : D) : d∈dirs := by cases d <;> decide
theorem someTag {P : α → Prop} {x : α} (m : x∈l) (h : P x) :
    1≤tot l (fun y => tag (P y)) := by
  have t : ∀l : List α,0≤tot l (fun y => tag (P y)) := by
    intro a;rw [←zeroTot a];apply minTot;intros;unfold tag;split <;> decide
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [consTot]
    rcases List.mem_cons.mp m with rfl|u
    · rw [yes h];have := t l;omega
    have := ih u;unfold tag at *;split <;> omega

theorem partition (c : Graph) : (c.edges.length:Int)=c.e+c.r := by
  rw [Graph.e,Graph.r,←addTot,←oneTot]
  apply changeTot;intros;unfold tag;split <;> simp_all
theorem costEq (c : Graph) : c.cost=c.r+c.g-1 := by
  unfold Graph.cost Graph.g;have := partition c;omega

theorem handshake (g : Placed p c) : tot c.nodes c.deg = c.e+c.e+c.r := by
  rw [show c.e+c.e+c.r=c.e+c.edges.length by have := partition c;omega,Graph.e,←oneTot,←addTot]
  unfold Graph.deg;rw [swapTot];apply changeTot
  intro s m
  rw [addTot,delta g.nv,delta g.nv]
  have h := g.anchor s m
  unfold Graph.inner tag;grind

theorem unitDegree (g : Placed p c) (m : v∈c.nodes) (n : s∈c.edges) :
    tot dirs (fun d => tag (s.onRay v d))=tag (s.a=v)+tag (s.b=v) := by
  have j : ¬s.mid v := fun f => (g.openSeg _ n _ f).2 m
  have k := away (g.ok _ n).2
  rw [once ds _ (by unfold Edge.onRay Edge.port;grind),←tagOr (by grind)]
  apply congrArg tag;apply propext
  constructor
  · unfold Edge.onRay Edge.port;grind
  rintro (rfl|rfl)
  · exact ⟨_,allD _,.inl (.inl ⟨rfl,rfl⟩)⟩
  exact ⟨_,allD _,.inl (.inr ⟨rfl,rfl⟩)⟩
theorem degree (g : Placed p c) (m : v∈c.nodes) :
    c.deg v=tot dirs (fun d => tag (c.wall v d)) := by
  rw [Graph.deg,changeTot (fun s n => (unitDegree g m n).symm),swapTot]
  apply changeTot;intro d _
  exact once g.ne _ (fun _ u _ t => g.simple _ u _ t _ _)

theorem triple (P : D → Prop) {a b d : D} (x : P a) (y : P b) (z : P d)
    (i : a≠b) (j : b≠d) (k : a≠d) :
    3≤tot dirs (fun d => tag (P d)) := by
  have e (t : D) : tot dirs (fun i => tag (t=i))=1 := (delta ds _).trans (yes (allD t))
  have u : tot dirs (fun i => tag (a=i)+tag (b=i)+tag (d=i))=3 := by
    rw [addTot,addTot,e,e,e];decide
  rw [←u];apply minTot;intro t _
  unfold tag;grind
theorem leastDegree (g : Placed p c) (m : v∈c.nodes) : 3≤c.deg v := by
  obtain ⟨_,_,_,x,y,z,i,j,k⟩ := g.reduced _ m
  rw [degree g m];exact triple _ x y z i j k
theorem degreeBound (g : Placed p c) : (c.nodes.length:Int)≤c.r+2*c.g-2 := by
  have l : tot c.nodes (fun _ => 3) ≤ tot c.nodes c.deg := minTot (fun _ => leastDegree g)
  have t (a : List V) : tot a (fun _ => 3) = 3*(a.length:Int) := by induction a <;> simp <;> omega
  rw [t,handshake g] at l;unfold Graph.g;omega

end Net45
