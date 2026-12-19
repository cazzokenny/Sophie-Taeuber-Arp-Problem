import Plus.RayChord
open Poly Junction Few
namespace HalfNet
open D
set_option maxHeartbeats 2300000
variable {s : Int} {m : Nat} {ps : List Box} {p q : Box} {v w : V}
def leftOf (p : Box) (v : V) := p.b≤v.x ∧ p.f≤v.z
def upper (p : Box) (v : V) := v.y≤p.c ∧ v.z≤p.e
def lower (p : Box) (v : V) := v.x≤p.a ∧ p.d≤v.y

def full (ps : List Box) (v : V) := runs ps v E ∧ runs ps v D.L ∧ runs ps v S
theorem sector (h : p.ok) (a : stopAt v E p) (c : stopAt v D.L p) (f : stopAt v S p) :
    leftOf p v ∨ upper p v ∨ lower p v := by
  simp only [stopAt,leftOf,upper,lower,Box.ok,V.z] at *;omega

theorem full.classify (g : Half s m ps) (l : full ps v) (x : p∈ps) :
    leftOf p v ∨ upper p v ∨ lower p v :=
  sector (g.part.ok p x) (l.1 _ x) (l.2.1 _ x) (l.2.2 _ x)

def bottomBox (s : Int) (v : V) : Box := ⟨v.x,2*s,0,v.y,v.x,2*s⟩
def highBox (s : Int) (v : V) : Box := ⟨max 0 (v.z-s),2*s-v.y,v.y,s,v.z,2*s⟩
def lowBox (s : Int) (v : V) : Box := ⟨0,v.x,0,min s v.z,0,v.z⟩

theorem highOk (h : interior s v) : (highBox s v).ok := by
  simp only [Box.ok,highBox,interior,V.z] at *;omega
theorem highIn (h : interior s v) (t : Cell) :
    (highBox s v).has t ↔ domain s t ∧ v.y≤t.y ∧ v.z≤t.z := by
  have := t.low;have := t.high
  simp only [domain,Box.has,highBox,interior,V.z] at *;omega
theorem lowOk (h : interior s v) : (lowBox s v).ok := by
  simp only [Box.ok,lowBox,interior,V.z] at *;omega
theorem lowIn (h : interior s v) (t : Cell) :
    (lowBox s v).has t ↔ domain s t ∧ t.x<v.x ∧ t.z<v.z := by
  have := t.low;have := t.high
  simp only [domain,Box.has,lowBox,interior,V.z] at *;omega

theorem lowerW (g : Half s m ps) (h : interior s v) (f : full ps v) :
    ∃ i, 0<i ∧ measure s m i (2*v.y*(2*s-v.x)-v.y^2) := by
  have l := h
  unfold interior V.z at l
  obtain ⟨i,hi,e⟩ := g.weight (r:=bottomBox s v) (by simp only [Box.ok,bottomBox];omega)
    (by intro t k;simp only [domain,Box.has,bottomBox] at k ⊢;omega) (by
      intro p a t u c d k
      have := f.classify g a;have := g.board.inside p a
      have := u.low;have := t.low;have := u.high;have := t.high
      simp only [bottomBox,withinWin,bounds,Box.has,leftOf,upper,lower,V.z] at *;omega)
  refine ⟨i,hi,?_⟩
  rw [show (bottomBox s v).area=2*v.y*(2*s-v.x)-v.y^2 by simp only [Box.area,bottomBox];grind] at e
  exact e

theorem upperW (g : Half s m ps) (h : interior s v) (f : full ps v) (z : s≤v.z) :
    ∃ i, 0<i ∧ measure s m i (2*(s-v.y)*(2*s-v.z)) := by
  obtain ⟨i,hi,e⟩ := g.weight (highOk h) (fun t u => ((highIn h t).mp u).1) (by
    intro p a t u c d k
    rw [highIn h] at k ⊢
    have := f.classify g a;have := g.board.inside p a
    have := u.low;have := t.low;have := u.high;have := t.high
    simp only [withinWin,bounds,domain,Box.has,leftOf,upper,lower,V.z] at *;omega)
  have eq : (highBox s v).area=2*(s-v.y)*(2*s-v.z) := by
    simp only [Box.area,highBox,Int.max_eq_right (by omega : 0≤v.z-s)];grind
  rw [eq] at e;exact ⟨i,hi,e⟩

theorem leftW (g : Half s m ps) (h : interior s v) (f : full ps v) (z : v.z<s) :
    ∃ i, 0<i ∧ measure s m i (v.z^2-v.y^2) := by
  obtain ⟨i,hi,e⟩ := g.weight (lowOk h) (fun t u => ((lowIn h t).mp u).1) (by
    intro p a t u c d k
    rw [lowIn h] at k ⊢
    have := f.classify g a;have := g.board.inside p a
    have := u.low;have := t.low;have := u.high;have := t.high
    simp only [withinWin,bounds,domain,Box.has,leftOf,upper,lower,V.z] at *;omega)
  have eq : (lowBox s v).area=v.z^2-v.y^2 := by
    simp only [Box.area,lowBox,Int.min_eq_right (by omega : v.z≤s)]
    unfold V.z;grind
  rw [eq] at e;exact ⟨i,hi,e⟩
end HalfNet
