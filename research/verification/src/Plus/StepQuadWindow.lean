import Plus.RayDecide
open Poly HalfNet
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

/- Local seam geometry for arbitrary tight support boxes.
The size and area assumptions enter only in Quad. -/
def Deep (P : Box) (v : V) :=
  P.a<v.x ∧ v.x<P.b ∧ P.c<v.y ∧ v.y<P.d ∧ P.e<v.z ∧ v.z<P.f
def Inside (P p : Box) :=
  P.a≤p.a ∧ p.b≤P.b ∧ P.c≤p.c ∧ p.d≤P.d ∧ P.e≤p.e ∧ p.f≤P.f

structure Web (P : Box) (ps : List Box) : Prop where
  ok : ∀ p∈ps,p.ok
  inside : ∀ p∈ps,Inside P p
  sep : ∀ p∈ps, ∀ q∈ps,p≠q → split p q
  cover : ∀ t, P.has t → ∃ p ∈ ps,p.has t

structure Quad (P : Box) (ps : List Box) : Prop extends Web P ps where
  size : ps.length≤4
  nonsquare : ∀ p∈ps,∀ u : Int,p.area≠u^2

def Start (P : Box) (v : V) (d : D) := P.has (A v d) ∧ P.has (B v d)
def Place (P : Box) (ps : List Box) (v : V) := Deep P v ∧ joint ps v
theorem beginAt (a : Deep P v) (d : D) : Start P v d := by
  cases d <;> simp only [Deep,Start,A,B,rev,nxt,Box.has,V.z] at * <;> omega
theorem boxUnique (b : Web P ps) (x : p∈ps) (y : q∈ps) {t : Cell}
    (l : p.has t) (r : q.has t) : p=q := by
  by_cases e : p=q
  · exact e
  have := b.sep _ x _ y e
  unfold split at this;unfold Box.has at l r;omega
theorem boxBends (b : Web P ps) (j : joint ps v) (d : D) :
    ray ps v d ∨ ray ps v (nxt d) ∨ ray ps v (nxt (nxt d)) := by
  by_cases h : ray ps v d
  · exact .inl h
  by_cases g : ray ps v (nxt d)
  · exact .inr (.inl g)
  right;right
  obtain ⟨p,t,e⟩ := notRay h
  obtain ⟨q,l,r⟩ := notRay g
  have x := r.2
  rw [adjacent] at x
  have := boxUnique b t l e.1 x
  subst q
  intro a y u
  have z := u.2
  rw [adjacent] at z
  have := boxUnique b t y r.1 z
  subst a
  obtain ⟨q,⟨l,w⟩,f⟩ := extra j p
  exact four d e r u w (b.sep _ t _ l f)
theorem boxAround (b : Web P ps) (j : joint ps v) : star (ray ps v) := by
  have g := boxBends b j
  have a := g E
  have c := g N
  have d := g L
  have e := g W
  have f := g S
  have h := g R
  simp only [nxt] at a c d e f h;unfold star;grind
theorem boxSeam (b : Web P ps) (m : p∈ps)
    (h : p.has (A v d) ∧ ¬ p.has (B v d) ∨ p.has (B v d) ∧ ¬ p.has (A v d)) :
    ray ps v d := by
  intro q g e
  rcases h with h|h
  · have := boxUnique b m g h.1 e.1
    subst q;exact h.2 e.2
  have := boxUnique b m g h.1 e.2
  subst q;exact h.2 e.1

end Quad05
