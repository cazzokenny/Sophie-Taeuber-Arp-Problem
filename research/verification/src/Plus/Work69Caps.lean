import Plus.Work69Reflect
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

theorem upper (u : Exact s (hZ v w) 2 p) (h : toward v E w) (t : Cell) :
    p.has t ↔ (hex s).has t ∧ v.y≤t.y ∧ v.z≤t.z ∧ t.x<w.x := by
  have := t.low;have := t.high
  rw [u t]
  simp only [hZ,V.z,toward] at h ⊢
  grind

theorem lower (l : Exact s (hZ v w) 3 q) (h : toward v E w) (t : Cell) :
    q.has t ↔ (hex s).has t ∧ t.y<v.y ∧ v.x≤t.x ∧ t.z<w.z := by
  have := t.low;have := t.high
  rw [l t]
  simp only [hZ,V.z,toward] at h ⊢
  grind

theorem opposite (l : Exact s (hZ v w) 3 q) (h : toward v E w) (t : Cell) :
    (bar q).has t ↔ (hex s).has t ∧ -v.y≤t.y ∧ v.x≤t.z ∧ t.x<w.z := by
  rw [show (bar q).has t ↔ q.has (barCell t) by
    simp only [bar,invert,M,turn,Box.has,barCell];omega, lower l h]
  simp only [hex,Box.has,barCell]
  omega

/-- The two transverse cells become nested after reflection. The
direction of containment is determined by the common height. -/
theorem reflectedCaps (u : Exact s (hZ v w) 2 p) (l : Exact s (hZ v w) 3 q)
    (h : toward v E w) (a : p.ok) (b : q.ok) :
    Under p (bar q) ∨ Under (bar q) p := by
  by_cases e : 0≤v.y
  · left
    apply Junction.coordinates a
    intro t m
    obtain ⟨g,i,j,d⟩ := (upper u h t).mp m
    apply (opposite l h t).mpr
    simp only [V.z,toward] at j h ⊢
    exact ⟨g,by omega,by omega,by omega⟩
  right
  apply Junction.coordinates (barAction.ok _ b)
  intro t m
  obtain ⟨g,i,j,d⟩ := (opposite l h t).mp m
  apply (upper u h t).mpr
  simp only [V.z,toward] at d h ⊢
  exact ⟨g,by omega,by omega,by omega⟩

end Floor69
