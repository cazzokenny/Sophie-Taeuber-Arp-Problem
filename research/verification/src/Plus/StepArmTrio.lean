import Plus.StepArmSize
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}

open Few (Action rotate reflect shift)
variable {a b c : Box}
def Good (s : Int) (k : Nat) (p : Box) := p.ok ∧ (k:Int)*p.area=6*s^2
structure Trio (s : Int) (k : Nat) (r p q a : Box) : Prop where
  pos : 0<s
  big : 11≤k
  first : Good s k p
  second : Good s k q
  third : Good s k a
  pq : ¬Cong p q
  qa : ¬Cong q a
  ap : ¬Cong a p
  all : Covers r [p,q,a]

def Three (s : Int) (k : Nat) (r : Box) := ∃ p q a, Trio s k r p q a
abbrev Board (s : Int) (k : Nat) (w h : Int) (p q a : Box) := Trio s k (tile w h 0) p q a

theorem Trio.cycle (g : Trio s k r p q a) : Trio s k r q a p := by
  refine ⟨g.pos,g.big,g.second,g.third,g.first,g.qa,g.ap,g.pq,?_⟩
  intro t;have h := g.all t;simp only [mass] at h ⊢;omega
theorem Trio.swap (g : Trio s k r p q a) : Trio s k r q p a := by
  refine ⟨g.pos,g.big,g.second,g.first,g.third,fun t => g.pq t.symm,fun t => g.ap t.symm,
    fun t => g.qa t.symm,?_⟩
  intro t;have h := g.all t;simp only [mass] at h ⊢;omega
theorem Trio.rev (g : Trio s k r p q a) : Trio s k r p a q := g.cycle.swap.cycle.cycle

theorem Trio.map (g : Trio s k r p q a) {f : Box → Box} (m : Action f) :
    Trio s k (f r) (f p) (f q) (f a) := by
  have h (x : Box) (n : Good s k x) : Good s k (f x) :=
    ⟨m.ok _ n.1,by rw [←(m.iso x).sameArea];exact n.2⟩
  have d (x y : Box) (n : ¬Cong x y) (u : Cong (f x) (f y)) : False :=
    n ((m.iso x).trans (u.trans (m.iso y).symm))
  refine ⟨g.pos,g.big,h p g.first,h q g.second,h a g.third,d _ _ g.pq,d _ _ g.qa,d _ _ g.ap,?_⟩
  intro t
  obtain ⟨u,e⟩ := m.cell t
  have v := g.all u
  simp only [mass,Box.ind,e] at v ⊢;exact v

theorem Three.map {f : Box → Box} (m : Action f) (g : Three s k r) : Three s k (f r) := by
  obtain ⟨_,_,_,t⟩ := g;exact ⟨_,_,_,t.map m⟩

theorem transport (h : Cong p q) : Three s k p ↔ Three s k q := by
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
end Arm05
