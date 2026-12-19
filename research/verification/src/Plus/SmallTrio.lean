import Plus.SmallPerfect
open Poly Peel
namespace Few
set_option maxHeartbeats 1600000
variable {p q r a b c : Box} {s : Int}

def Good (s : Int) (p : Box) := p.ok ∧ 3*p.area=2*s^2
structure Trio (s : Int) (r p q a : Box) : Prop where
  pos : 0<s
  first : Good s p
  second : Good s q
  third : Good s a
  pq : ¬Cong p q
  qa : ¬Cong q a
  ap : ¬Cong a p
  all : Covers r [p,q,a]

def Three (s : Int) (r : Box) := ∃ p q a, Trio s r p q a
abbrev Board (s : Int) (p q a : Box) := Trio s (tile s s 0) p q a

theorem Trio.cycle (g : Trio s r p q a) : Trio s r q a p := by
  refine ⟨g.pos,g.second,g.third,g.first,g.qa,g.ap,g.pq,?_⟩
  intro t;have h := g.all t;simp only [mass] at h ⊢;omega
theorem Trio.swap (g : Trio s r p q a) : Trio s r q p a := by
  refine ⟨g.pos,g.second,g.first,g.third,fun t => g.pq t.symm,fun t => g.ap t.symm,
    fun t => g.qa t.symm,?_⟩
  intro t;have h := g.all t;simp only [mass] at h ⊢;omega
theorem Trio.rev (g : Trio s r p q a) : Trio s r p a q := g.cycle.swap.cycle.cycle

structure Action (f : Box → Box) : Prop where
  iso : ∀ p, Cong p (f p)
  ok : ∀ p, p.ok → (f p).ok
  cell : ∀ t, ∃ u, ∀ p, (f p).has t ↔ p.has u

theorem Trio.map (g : Trio s r p q a) {f : Box → Box} (m : Action f) :
    Trio s (f r) (f p) (f q) (f a) := by
  have h (x : Box) (k : Good s x) : Good s (f x) :=
    ⟨m.ok _ k.1,by rw [←(m.iso x).sameArea];exact k.2⟩
  have d (x y : Box) (n : ¬Cong x y) (u : Cong (f x) (f y)) : False :=
    n ((m.iso x).trans (u.trans (m.iso y).symm))
  refine ⟨g.pos,h p g.first,h q g.second,h a g.third,d _ _ g.pq,d _ _ g.qa,d _ _ g.ap,?_⟩
  intro t
  obtain ⟨u,e⟩ := m.cell t
  have v := g.all u
  simp only [mass,Box.ind,e] at v ⊢;exact v

theorem shift (x y : Int) : Action (fun p => move p x y) := by
  refine ⟨fun p => .move p x y,?_,?_⟩
  · intro p h;simp only [move,Box.ok] at *;omega
  intro t
  exact ⟨⟨t.x-x,t.y-y,t.z-x-y,by have := t.low;omega,by have := t.high;omega⟩,
    fun p => by simp only [move,Box.has];omega⟩
theorem rotate : Action turn := by
  refine ⟨Cong.turn,?_,?_⟩
  · intro p h;simp only [turn,Box.ok] at *;omega
  intro t
  exact ⟨⟨t.z,-t.x-1,t.y,by have := t.high;omega,by have := t.low;omega⟩,
    fun p => by simp only [turn,Box.has];omega⟩
theorem reflect : Action mirror := by
  refine ⟨Cong.mirror,?_,?_⟩
  · intro p h;simp only [mirror,Box.ok] at *;omega
  intro t
  exact ⟨⟨t.y,t.x,t.z,by have := t.low;omega,by have := t.high;omega⟩,
    fun p => by simp only [mirror,Box.has];omega⟩

theorem Three.map {f : Box → Box} (m : Action f) (g : Three s r) : Three s (f r) := by
  obtain ⟨_,_,_,t⟩ := g;exact ⟨_,_,_,t.map m⟩

theorem transport (h : Cong p q) : Three s p ↔ Three s q := by
  induction h with
  | refl => rfl
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm
  | move p x y =>
    refine ⟨Three.map (shift x y),fun g => ?_⟩
    have h := Three.map (shift (-x) (-y)) g
    rwa [show move (move p x y) (-x) (-y)=p by cases p;simp only [move,Box.mk.injEq];omega] at h
  | mirror p =>
    refine ⟨Three.map reflect,fun g => ?_⟩
    exact Three.map reflect g
  | turn p =>
    refine ⟨Three.map rotate,fun g => ?_⟩
    have h := ((((g.map rotate).map rotate).map rotate).map rotate).map rotate
    rwa [show turn (turn (turn (turn (turn (turn p)))))=p by cases p;simp [turn]] at h
#print axioms transport
end Few
