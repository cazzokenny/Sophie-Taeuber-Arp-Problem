import Plus.NetBirth
import Plus.RayPass
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

structure Edge where
  a : V
  b : V
  dir : D
deriving DecidableEq
def Up (d : D) := d=E ∨ d=N ∨ d=R
def Edge.valid (s : Edge) := Up s.dir ∧ toward s.a s.dir s.b
def Edge.mid (s : Edge) (v : V) := toward s.a s.dir v ∧ toward v s.dir s.b
def Edge.port (s : Edge) (v : V) (d : D) :=
  (v=s.a ∧ d=s.dir) ∨ (v=s.b ∧ d=rev s.dir)
def Edge.onRay (s : Edge) (v : V) (d : D) :=
  s.port v d ∨ (s.mid v ∧ (d=s.dir ∨ d=rev s.dir))

structure Graph where
  nodes : List V
  edges : List Edge

def Graph.wall (c : Graph) : Gates := fun v d => ∃s∈c.edges,s.onRay v d
def Graph.link (c : Graph) (v : V) (d : D) (w : V) :=
  ∃s∈c.edges, (v=s.a ∧ d=s.dir ∧ w=s.b) ∨ (v=s.b ∧ d=rev s.dir ∧ w=s.a)
def Graph.adj (c : Graph) (v w : V) := ∃d,c.link v d w
def Graph.inner (c : Graph) (s : Edge) := s.a∈c.nodes ∧ s.b∈c.nodes
def Graph.free (c : Graph) (v : V) (d : D) := ∃ w,c.link v d w ∧ w∉c.nodes
def Graph.three (c : Graph) (v : V) :=
  ∃a b d, c.wall v a ∧ c.wall v b ∧ c.wall v d ∧ a≠b ∧ b≠d ∧ a≠d
def Graph.connected (c : Graph) :=
  ∀ U : V → Prop, (∃v∈c.nodes,U v) → (∃w∈c.nodes,¬U w) →
    ∃v∈c.nodes,∃w∈c.nodes,U v ∧ ¬U w ∧ c.adj v w

/-- Incidence conditions for the straight graph after suppressing bivalent sites.
    Boundary vertices are not listed. A spoke has exactly one listed end. -/
structure Placed (p : Box) (c : Graph) : Prop where
  nv : c.nodes.Nodup
  ne : c.edges.Nodup
  core : ∀v∈c.nodes, Deep p v
  ok : ∀s∈c.edges,s.valid
  ends : ∀s∈c.edges,(Deep p s.a ↔ s.a∈c.nodes) ∧ (Deep p s.b ↔ s.b∈c.nodes)
  anchor : ∀s∈c.edges,s.a∈c.nodes ∨ s.b∈c.nodes
  openSeg : ∀s∈c.edges,∀ v,s.mid v → Deep p v ∧ v∉c.nodes
  simple : ∀s∈c.edges,∀r∈c.edges,∀ v d,s.onRay v d → r.onRay v d → s=r
  separate : ∀s∈c.edges,∀r∈c.edges,∀ v d,s.mid v → r.onRay v d → s=r
  reduced : ∀v∈c.nodes,c.three v
  nonempty : c.nodes ≠ []
  conn : c.connected

variable {c : Graph} {s r : Edge} {i j : D}
theorem flipDir (d : D) : rev (rev d)=d := by cases d <;> rfl
theorem anti (d : D) : d≠rev d := by cases d <;> decide
theorem symRay (k : s.valid) (h : s.onRay v d) : s.onRay (step v d) (rev d) := by
  obtain ⟨a,b,i⟩ := s
  simp only [Edge.onRay,Edge.mid,Edge.port,Edge.valid,Up] at *
  rcases k with ⟨(rfl|rfl|rfl),k⟩ <;>
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨h,rfl|rfl⟩ <;>
    simp only [rev,step,toward,V.z] at * <;>
    cases v <;> (try cases a) <;> (try cases b) <;> simp at * <;> omega

theorem Graph.turnLink (l : c.link v d w) : c.link w (rev d) v := by
  obtain ⟨s,m,h⟩ := l;exact ⟨s,m,by grind [flipDir]⟩
theorem Graph.mirror (l : c.adj v w) : c.adj w v := by
  obtain ⟨_,a⟩ := l;exact ⟨_,turnLink a⟩
theorem Graph.hereLink (l : c.link v d w) : c.wall v d := by
  obtain ⟨s,m,h⟩ := l;exact ⟨s,m,.inl (by unfold Edge.port;grind)⟩
theorem Placed.symm (g : Placed p c) (l : c.wall v d) : c.wall (step v d) (rev d) := by
  obtain ⟨s,m,h⟩ := l;exact ⟨s,m,symRay (g.ok _ m) h⟩
theorem Placed.linkAt (g : Placed p c) (m : v∈c.nodes) (a : c.wall v d) :
    ∃w,c.link v d w := by
  obtain ⟨s,t,h⟩ := a
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨k,_⟩
  · exact ⟨s.b,s,t,.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨s.a,s,t,.inr ⟨rfl,rfl,rfl⟩⟩
  exact ((g.openSeg _ t _ k).2 m).elim
theorem Placed.points (g : Placed p c) (l : c.link v d w) : toward v d w := by
  obtain ⟨s,m,h⟩ := l;have := (g.ok s m).2
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact this
  exact backward this
theorem Placed.determinate (g : Placed p c) {u : V} (l : c.link v d w) (r : c.link v d u) : w=u := by
  obtain ⟨a,m,k⟩ := l;obtain ⟨b,n,h⟩ := r
  have : a=b := g.simple a m b n v d (.inl (by unfold Edge.port;grind)) (.inl (by unfold Edge.port;grind))
  subst b;have := anti a.dir;grind

end Net45
