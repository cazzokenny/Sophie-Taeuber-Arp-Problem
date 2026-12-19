import Plus.StepSelInvert
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {R : Type} [CommRing R] {A B X Y : R}

inductive Branch where
  | ordinary | left | middle

/-- The shifts are 0, A and B. The branch records which of the first two
    radicands vanishes in the base field, before scalar extension. -/
def Branch.valid (m : Branch) (A X : R) := match m with
  | .ordinary => UnitV X ∧ UnitV (X+A)
  | .left => X=0
  | .middle => X+A=0

def Branch.a (m : Branch) (A B X : R) := match m with
  | .left => (X+A)*(X+B)
  | _ => X

def Branch.b (m : Branch) (A B X : R) := match m with
  | .middle => X*(X+B)
  | _ => X+A

/-- Chord addition of the point (-d,0). -/
def Chord (d : R) (h k : Half A B X Y) :=
  ∃ l,(h.U+d)*l=h.V ∧ k.U=l*l-A-B-h.U+d ∧ k.V= -l*(k.U+d)

namespace Roots
variable (w : Roots A B X Y)

def α (m : Branch) := match m with
  | .left => w.s*w.t
  | _ => w.r
def β (m : Branch) := match m with
  | .middle => w.r*w.t
  | _ => w.s

def P : Roots A B X Y :=
  ⟨-w.r,w.s,-w.t,by have := w.first;grind,w.mid,by have := w.last;grind,
    by have := w.prod;grind⟩
def Q : Roots A B X Y :=
  ⟨w.r,-w.s,-w.t,w.first,by have := w.mid;grind,by have := w.last;grind,
    by have := w.prod;grind⟩

theorem shiftP (s : Smooth A B) : Chord A (w.half s) (w.P.half s) := by
  have a := w.first;have b := w.mid;have c := w.last
  refine ⟨w.r+w.t,?_,?_,?_⟩ <;> dsimp only [half,v,u,P] <;> grind

theorem shiftQ (s : Smooth A B) : Chord 0 (w.half s) (w.Q.half s) := by
  have a := w.first;have b := w.mid;have c := w.last
  refine ⟨w.s+w.t,?_,?_,?_⟩ <;> dsimp only [half,v,u,Q] <;> grind

theorem signs (m : Branch) :
    (w.P.α m,w.P.β m)=(-w.α m,w.β m) ∧ (w.Q.α m,w.Q.β m)=(w.α m,-w.β m) := by
  cases m <;> simp only [α,β,P,Q,Prod.mk.injEq] <;> grind

theorem squares (m : Branch) :
    w.α m*w.α m=m.a A B X ∧ w.β m*w.β m=m.b A B X := by
  have a := w.first;have b := w.mid;have c := w.last
  cases m <;> simp only [α,β,Branch.a,Branch.b] <;> grind
end Roots

theorem Branch.units {m : Branch} (k : m.valid A X) (s : Smooth A B) :
    UnitV (m.a A B X) ∧ UnitV (m.b A B X) := by
  obtain ⟨a,b,c⟩ := s
  cases m <;> dsimp only [Branch.a,Branch.b,Branch.valid] at *
  · exact k
  · rw [show X+A=A by grind,show X+B=B by grind];exact ⟨a.mul b,a⟩
  rw [show X+B=B-A by grind]
  have u : UnitV X := by obtain ⟨z,f⟩ := a;exact ⟨-z,by grind⟩
  exact ⟨u,u.mul c⟩
end Sel05
