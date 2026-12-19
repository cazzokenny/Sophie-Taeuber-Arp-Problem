import Plus.Junction
open Poly Peel
namespace Junction
set_option maxHeartbeats 1600000
theorem coordinates {p q : Box} (h : p.ok) (e : ∀ t, p.has t → q.has t) :
    q.a≤p.a ∧ p.b≤q.b ∧ q.c≤p.c ∧ p.d≤q.d ∧ q.e≤p.e ∧ p.f≤q.f := by
  unfold Box.ok at h
  have g (i j : Int) (ab : p.a≤i ∧ i<p.b) (cd : p.c≤j ∧ j<p.d) (ef : p.e≤i+j+1 ∧ i+j<p.f) :
      q.a≤i ∧ i<q.b ∧ q.c≤j ∧ j<q.d := by
    have f := e ⟨i,j,max (i+j) p.e,by omega,by omega⟩ (by simp [Box.has];omega)
    simp only [Box.has] at f;omega
  have a := g p.a (max p.c (p.e-p.a-1)) (by omega) (by omega) (by omega)
  have b := g (p.b-1) (min (p.d-1) (p.f-p.b)) (by omega) (by omega) (by omega)
  have c := g (max p.a (p.e-p.c-1)) p.c (by omega) (by omega) (by omega)
  have d := g (min (p.b-1) (p.f-p.d)) (p.d-1) (by omega) (by omega) (by omega)
  have m := e ⟨max p.a (p.e-p.d),p.e-max p.a (p.e-p.d)-1,p.e,by omega,by omega⟩
  have n := e ⟨min (p.b-1) (p.f-p.c-1),p.f-1-min (p.b-1) (p.f-p.c-1),p.f-1,by omega,by omega⟩
  by_cases k : p.e=p.a+p.c
  · have v := e ⟨p.a,p.c,p.e,by omega,by omega⟩
    by_cases f : p.f=p.b+p.d
    · have w := e ⟨p.b-1,p.d-1,p.f-1,by omega,by omega⟩
      simp only [Box.has] at v w;omega
    simp only [Box.has] at v n;omega
  by_cases f : p.f=p.b+p.d
  · have w := e ⟨p.b-1,p.d-1,p.f-1,by omega,by omega⟩
    simp only [Box.has] at m w;omega
  simp only [Box.has] at m n;omega

theorem ext {p q : Box} (a : p.ok) (b : q.ok) (e : ∀ t, p.has t ↔ q.has t) : p=q := by
  have u := coordinates a (fun t => (e t).1)
  have v := coordinates b (fun t => (e t).2)
  cases p;cases q;simp only [Box.mk.injEq] at *;omega

def inside (s x y : Int) := -s<x ∧ x<s ∧ -s<y ∧ y<s ∧ -s<x+y ∧ x+y<s
def equal (s : Int) (k : Nat) (p : Box) := p.ok ∧ ∃ i, weight s k i p
def valid (s : Int) (k : Nat) (a b c : Box) := equal s k a ∧ equal s k b ∧ equal s k c
def sectors (s x y : Int) (a b c : Box) :=
  ∀ t : Cell,
   (a.has t ↔ (hex s).has t ∧ y≤t.y ∧ x+y≤t.z) ∧
   (b.has t ↔ (hex s).has t ∧ x≤t.x ∧ t.y<y) ∧
   (c.has t ↔ (hex s).has t ∧ t.x<x ∧ t.z<x+y)
def inverted (s x y : Int) (a b c : Box) :=
  ∀ t : Cell,
   (a.has t ↔ (hex s).has t ∧ t.y<y ∧ t.z<x+y) ∧
   (b.has t ↔ (hex s).has t ∧ t.x<x ∧ y≤t.y) ∧
   (c.has t ↔ (hex s).has t ∧ x≤t.x ∧ x+y≤t.z)
def matching (p a b c : Box) :=
  (Cong p a ∧ Cong p b) ∨ (Cong p b ∧ Cong p c) ∨ (Cong p c ∧ Cong p a)
def HasArms (s : Int) (k : Nat) (a b c : Box) :=
  ∃ i : Nat, ∃ w : Int, 1≤i ∧ 3*i≤k ∧ 0<w ∧ k*w=3*i*s ∧ matching (tile w s 0) a b c

variable {s x y : Int} {k : Nat} {a b c : Box}
theorem canonical (f : Free k) (p : 0<k) (hx : 0≤x) (hy : 0≤y) (z : x+y<s)
    (h : valid s k a b c) (e : sectors s x y a b c) : HasArms s k a b c := by
  obtain ⟨an,ae,aw,_⟩ := rays hx hy z
  have a1 : a=north s x y := by
    apply ext h.1.1 an
    intro t
    rw [(e t).1];have := t.low;have := t.high
    simp only [Box.has,hex,north];omega
  have b1 : b=east s x y := by
    apply ext h.2.1.1 ae
    intro t
    rw [(e t).2.1];have := t.low;have := t.high
    simp only [Box.has,hex,east];omega
  have c1 : c=west s x y := by
    apply ext h.2.2.1 aw
    intro t
    rw [(e t).2.2];have := t.low;have := t.high
    simp only [Box.has,hex,west];omega
  subst a b c
  obtain ⟨i,u⟩ := h.1.2
  obtain ⟨j,w⟩ := h.2.2.2
  obtain ⟨rfl,l,m,n,cg,t⟩ := fullY f p hx hy z u w
  exact ⟨i,s-x,l,m,by omega,n,.inl ⟨t.trans cg.symm,t⟩⟩
end Junction
