import Plus.Sectors
open Poly Peel
namespace Junction
set_option maxHeartbeats 1700000
variable {s x y : Int} {k : Nat} {a b c : Box}
def cycle (p : Box) := turn (turn (turn (turn p)))
def reflX (p : Box) := mirror (turn p)
theorem cycleCong (p : Box) : Cong p (cycle p) :=
  .trans (.turn _) (.trans (.turn _) (.trans (.turn _) (.turn _)))
theorem reflCong (p : Box) : Cong p (reflX p) := .trans (.turn _) (.mirror _)
theorem shift {p q : Box} (h : equal s k p) (g : Cong p q) (e : q.ok) : equal s k q := by
  obtain ⟨_,i,j⟩ := h
  refine ⟨e,i,?_⟩
  unfold weight at *;rwa [←g.sameArea]

def forced (s x y : Int) (k : Nat) :=
  ∀ a b c, valid s k a b c → sectors s x y a b c → HasArms s k a b c

theorem cycleRule (e : forced s y (-x-y) k) : forced s x y k := by
  intro a b c h u
  have rot (p : Box) (w : equal s k p) : equal s k (cycle p) := by
    apply shift w (cycleCong p)
    have := w.1
    simp only [Box.ok,cycle,turn] at *;omega
  have v : sectors s y (-x-y) (cycle c) (cycle a) (cycle b) := by
    intro t
    have l := u ⟨-t.z-1,t.x,-t.y-1,by have := t.low;omega,by have := t.high;omega⟩
    simp only [Box.has,hex,cycle,turn] at l ⊢
    grind
  obtain ⟨n,w,l,m,p,j,z⟩ := e _ _ _ ⟨rot c h.2.2,rot a h.1,rot b h.2.1⟩ v
  refine ⟨n,w,l,m,p,j,?_⟩
  rcases z with ⟨g,q⟩|⟨g,q⟩|⟨g,q⟩
  · exact .inr (.inr ⟨g.trans (cycleCong _).symm,q.trans (cycleCong _).symm⟩)
  · exact .inl ⟨g.trans (cycleCong _).symm,q.trans (cycleCong _).symm⟩
  · exact .inr (.inl ⟨g.trans (cycleCong _).symm,q.trans (cycleCong _).symm⟩)

theorem reflectRule (e : forced s (x+y) (-y) k) : forced s x y k := by
  intro a b c h u
  have refL (p : Box) (w : equal s k p) : equal s k (reflX p) :=
    shift w (reflCong p) (Edge.preserve 2 p w.1)
  have v : sectors s (x+y) (-y) (reflX b) (reflX a) (reflX c) := by
    intro t
    have l := u (Edge.change 2 t)
    simp only [Box.has,hex,reflX,mirror,turn,Edge.change] at l ⊢
    grind
  obtain ⟨n,w,l,m,p,j,z⟩ := e _ _ _ ⟨refL b h.2.1,refL a h.1,refL c h.2.2⟩ v
  refine ⟨n,w,l,m,p,j,?_⟩
  rcases z with ⟨g,q⟩|⟨g,q⟩|⟨g,q⟩
  · exact .inl ⟨q.trans (reflCong _).symm,g.trans (reflCong _).symm⟩
  · exact .inr (.inr ⟨q.trans (reflCong _).symm,g.trans (reflCong _).symm⟩)
  · exact .inr (.inl ⟨q.trans (reflCong _).symm,g.trans (reflCong _).symm⟩)

theorem orient (f : Free k) (p : 0<k) (h : inside s x y) : forced s x y k := by
  unfold inside at h
  have canon (u v : Int) (a : 0≤u) (b : 0≤v) (c : u+v<s) : forced s u v k :=
    fun _ _ _ => canonical f p a b c
  by_cases a : 0≤x
  · by_cases b : 0≤y
    · exact canon _ _ a b (by omega)
    by_cases g : 0≤x+y
    · exact reflectRule (canon _ _ g (by omega) (by omega))
    exact cycleRule (cycleRule (canon _ _ (by omega) (by omega) (by omega)))
  by_cases b : 0≤y
  · by_cases g : 0≤x+y
    · exact cycleRule (reflectRule (canon _ _ (by omega) (by omega) (by omega)))
    exact cycleRule (canon _ _ b (by omega) (by omega))
  exact cycleRule (cycleRule (reflectRule (canon _ _ (by omega) (by omega) (by omega))))

theorem arbitraryY (f : Free k) (p : 0<k) (h : inside s x y)
    (v : valid s k a b c) (e : sectors s x y a b c ∨ inverted s x y a b c) : HasArms s k a b c := by
  rcases e with u|u
  · exact orient f p h a b c v u
  have swap (p : Box) (w : equal s k p) : equal s k (mirror p) :=
    shift w (.mirror p) (Edge.preserve 1 p w.1)
  have l : sectors s y x (mirror c) (mirror b) (mirror a) := by
    intro t
    have l := u (Edge.change 1 t)
    simp only [Box.has,hex,mirror,Edge.change] at l ⊢;grind
  obtain ⟨n,w,lo,m,pos,j,z⟩ := orient f p (x:=y) (y:=x) (s:=s) (by unfold inside at *;omega)
    _ _ _ ⟨swap c v.2.2,swap b v.2.1,swap a v.1⟩ l
  refine ⟨n,w,lo,m,pos,j,?_⟩
  rcases z with ⟨g,q⟩|⟨g,q⟩|⟨g,q⟩
  · exact .inr (.inl ⟨q.trans (.symm (.mirror _)),g.trans (.symm (.mirror _))⟩)
  · exact .inl ⟨q.trans (.symm (.mirror _)),g.trans (.symm (.mirror _))⟩
  · exact .inr (.inr ⟨q.trans (.symm (.mirror _)),g.trans (.symm (.mirror _))⟩)
#print axioms arbitraryY
end Junction
