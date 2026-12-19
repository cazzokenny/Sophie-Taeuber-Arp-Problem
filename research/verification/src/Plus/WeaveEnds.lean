import Plus.WeaveEdge
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

/-- Beyond the boundary endpoint there is no unit gate. -/
theorem outside (a : Deep (hex s) v) (k : toward v d w) (h : ¬Deep (hex s) w)
    (b : ahead w d x) (u : both (hex s) x d) : False := by
  rcases b with rfl|b <;> cases d <;>
    simp only [both,Deep,Box.has,toward,V.z,A,B,rev,nxt] at * <;> omega

theorem Rail.toBeam (g : Division (hex s) ps) (t : Rail s ps v d w)
    (a : Deep (hex s) v) (b : ¬Deep (hex s) w) : Beam (gate ps) v d := by
  intro x l h
  rcases parts t.dir l with m|m
  · exact (t.cut _ l m).2 h
  exact outside a t.dir b m (g.cap h)

theorem Rail.suffix (h : Rail s ps v d w) (a : ahead v d x) (b : toward x d w) :
    Rail s ps x d w :=
  ⟨b,fun _ i j => h.cut _ (transit a i) j,fun _ i j => h.quiet _ (reach a i) j⟩

theorem hasInterior (h : Rail s ps v d w) (l : ¬Deep (hex s) v) (r : ¬Deep (hex s) w) :
    ∃x,Deep (hex s) x ∧ toward v d x ∧ toward x d w := by
  have p := (limits h.start.1).2.2.resolve_left l
  refine ⟨_,p,along v d,?_⟩
  rcases afterStep h.dir with e|e
  · exact (r (e ▸ p)).elim
  exact e

theorem anchored (g : Division (hex s) ps) (z : ¬HasChord s (gate ps))
    (a : MaxEdge s ps e) : Node s ps e.a ∨ Node s ps e.b := by
  by_cases h : Deep (hex s) e.a
  · exact .inl ⟨h,a.2.2.resolve_left (fun k => k h)⟩
  by_cases u : Deep (hex s) e.b
  · exact .inr ⟨u,a.2.1.2.resolve_left (fun k => k u)⟩
  have f := a.2.1.1
  obtain ⟨x,t,l,r⟩ := hasInterior f h u
  exact (z ⟨x,t,e.dir,(f.suffix (.inr l) r).toBeam g t u,
    ((f.flip g).suffix (.inr (backward r)) (backward l)).toBeam g t h⟩).elim

theorem atNode (a : MaxEdge s ps e) (n : Node s ps v) (t : e.onRay v d) :
    e.port v d := t.resolve_right (fun y => a.mid y.1 (.inr n.2))

theorem edgeTouch (g : Division (hex s) ps) (a : MaxEdge s ps e) :
    touch (hex s) e.a ∧ touch (hex s) e.b :=
  ⟨(limits a.2.1.1.start.1).1,(limits (a.2.flip g).1.1.start.1).1⟩

#print axioms anchored

end Weave
