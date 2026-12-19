import Plus.Inner
open Poly Peel
namespace Junction.Inner
set_option maxHeartbeats 1600000
variable {s c u v : Int} {p m : Nat} {a b d : Box}
theorem upright (z : Setup s c p m) (e : insideG s c u v)
    (q : raysG s c u v a b d) (w : valid s p a b d) :
    v=0 ∧ result s c u p m a b d := by
  by_cases l : 0≤v
  · exact standard z e l q w
  have r (p' : Box) (h : equal s p p') : equal s p (reflX p') :=
    shift h (reflCong p') (Edge.preserve 2 p' h.1)
  have h : raysG s c (u+v) (-v) (reflX b) (reflX a) (reflX d) := by
    intro t
    have f := q (Edge.change 2 t)
    simp only [Box.has,G,reflX,mirror,turn,Edge.change] at f ⊢;grind
  have m1 := standard z (by unfold insideG at *;omega) (by omega) h
    ⟨r b w.2.1,r a w.1,r d w.2.2⟩
  omega

def half (s c : Int) (a : Box) := move (turn (turn (turn a))) (c-s) 0

theorem halfCong (s c : Int) (a : Box) : Cong a (half s c a) :=
  .trans (.turn a) (.trans (.turn _) (.trans (.turn _) (.move _ _ _)))

/-- Study 06, nested Y, with both possible triples of directions. -/
theorem nestedY (z : Setup s c p m) (e : insideG s c u v)
    (w : valid s p a b d) (q : raysG s c u v a b d ∨ revG s c u v a b d) :
    v=0 ∧ (result s c u p m a b d ∨ result s c (c-s-u) p m a b d) := by
  rcases q with f|f
  · have g := upright z e f w; exact ⟨g.1,.inl g.2⟩
  have h : raysG s c (c-s-u) (-v) (half s c a) (half s c b) (half s c d) := by
    intro t
    have g := f ⟨c-s-1-t.x,-1-t.y,c-s-1-t.z,by have := t.high;omega,by have := t.low;omega⟩
    simp only [Box.has,G,half,move,turn] at g ⊢;grind
  have r (p' : Box) (k : equal s p p') : equal s p (half s c p') := by
    apply shift k (halfCong _ _ _)
    have a1 := k.1
    simp only [Box.ok,half,move,turn] at *;omega
  obtain ⟨l,a1,b1,i,t,o,x,y,z1,k⟩ := upright z (by unfold insideG at *;omega)
    h ⟨r a w.1,r b w.2.1,r d w.2.2⟩
  exact ⟨by omega,.inr ⟨a1,b1,i,t,o,x,y.trans (halfCong _ _ _).symm,
    z1.trans (halfCong _ _ _).symm,k.trans (halfCong _ _ _).symm⟩⟩
#print axioms nestedY
end Junction.Inner
