import Plus.SmallInclusion
open Poly Junction
namespace Few
set_option maxHeartbeats 1600000
variable {p q r : Box}

def Before (p q : Box) := p.b≤q.a ∨ p.d≤q.c ∨ p.f≤q.e

theorem cell {a b c d e f : Int} (x : a<b) (y : c<d) (z : e<f)
    (l : a+c<f) (u : e<b+d) :
    ∃ t : Cell, a≤t.x ∧ t.x<b ∧ c≤t.y ∧ t.y<d ∧ e≤t.z ∧ t.z<f := by
  let k := max e (a+c)
  let i := max a (k-d)
  let j := max c (k-i-1)
  exact ⟨⟨i,j,k,by unfold j i k;omega,by unfold j i k;omega⟩,
    by dsimp [j,i,k];omega⟩

theorem separate (a : p.ok) (b : q.ok) (h : ∀ t, p.has t → ¬q.has t) :
    Before p q ∨ Before q p := by
  by_cases n : Before p q ∨ Before q p
  · exact n
  unfold Before at n
  unfold Box.ok at a b
  obtain ⟨t,l⟩ := cell (a:=max p.a q.a) (b:=min p.b q.b) (c:=max p.c q.c) (d:=min p.d q.d)
    (e:=max p.e q.e) (f:=min p.f q.f) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact False.elim (h t (by unfold Box.has;omega) (by unfold Box.has;omega))

def Central (r : Box) := r.a+r.b+r.c+r.d=r.e+r.f
def opposite (r p : Box) := move (turn (turn (turn p))) (r.a+r.b) (r.c+r.d)
theorem flip (r p : Box) : Cong p (opposite r p) :=
  .trans (.turn _) (.trans (.turn _) (.trans (.turn _) (.move _ _ _)))

theorem contain (C : Central r) (d : ∀ t : Cell, p.has t → r.has t)
    (t : Cell) (e : (opposite r p).has t) : r.has t := by
  let v : Cell := ⟨r.a+r.b-t.x-1,r.c+r.d-t.y-1,r.e+r.f-t.z-1,
    by have := t.high;unfold Central at C;omega,by have := t.low;unfold Central at C;omega⟩
  unfold Central at C
  have a := d v (by simp only [Box.has,opposite,turn,move,v] at *;omega)
  simp only [v,Box.has] at a ⊢;omega

theorem nested (h : Before p q) (C : Central r) :
    Before p (opposite r p) ∨ Before (opposite r q) q := by
  simp only [Before,Central,opposite,move,turn] at *;omega

theorem turnIn (C : Central r) (a : p.ok) (b : q.ok) (d : ∀ t : Cell, p.has t → r.has t)
    (e : ∀ t : Cell, r.has t → p.has t ∨ q.has t)
    (pos : 0<p.area) (g : p.area=q.area)
    (h : Before (opposite r p) p ∨ Before p (opposite r p)) : Cong p q := by
  have ok : (opposite r p).ok := by simp only [Box.ok,opposite,turn,move] at *;omega
  have f := (flip r p).sameArea
  have u : opposite r p=q := by
    apply included ok b _ (by omega) (by omega)
    intro t y
    rcases e t (contain C d t y) with k|k
    · simp only [Box.has,Before] at h y k;omega
    exact k
  exact u ▸ flip r p

theorem bisect (C : Central r) (a : p.ok) (b : q.ok) (e : Covers r [p,q])
    (pos : 0<p.area) (g : p.area=q.area) : Cong p q := by
  have h (t : Cell) := e t
  simp only [mass,Box.ind] at h
  have d : ∀ t, p.has t → r.has t := fun t => by have := h t;grind
  have l : ∀ t, q.has t → r.has t := fun t => by have := h t;grind
  have F : ∀ t, r.has t → p.has t ∨ q.has t := fun t => by have := h t;grind
  have G : ∀ t, r.has t → q.has t ∨ p.has t := fun t => by have := h t;grind
  have L := turnIn C a b d F pos g
  have R := turnIn C b a l G (by omega) g.symm
  rcases separate a b (fun t => by have := h t;grind) with t|t
  · rcases nested t C with j|j
    · exact L (.inr j)
    exact (R (.inl j)).symm
  rcases nested t C with j|j
  · exact (R (.inr j)).symm
  exact L (.inl j)
#print axioms separate
#print axioms bisect
end Few
