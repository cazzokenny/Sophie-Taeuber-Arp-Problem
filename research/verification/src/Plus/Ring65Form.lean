import Plus.Ring65System
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def negSq (t : Int) : Int := (min t 0)^2
def patch (s a b : Int) := s^2+2*s*(a+b)+2*a*b+negSq a+negSq b
def cap (s b : Int) := 3*s^2+4*s*b-b^2+2*negSq b

def TypeOK (i j : D) := (i=W ∧ j=S) ∨ (i=W ∧ j=R) ∨ (i=S ∧ j=S) ∨
    (i=S ∧ j=R) ∨ (i=S ∧ j=E)

def surface (s a b c : Int) (i j : D) : Int :=
  (match j with
   | S => patch s c b
   | R => cap s b - patch s (-(c+b)) b
   | _ => cap s b) - if i=S then patch s a b else 0

def Identity (i j : D) := ∀s a b c : Int,
  -s<a → c<s → -s<b → b<s → -s<a+b → c+b<s → a<c →
  (wing s ⟨a,b⟩ ⟨c,b⟩ i j).area=surface s a b c i j

theorem mouthArea (s : Int) (v w : V) (i j : D) (n : Nat) :
    (mouth s v w n i j).area =
    (wing s (wind spin n v) (wind spin n w) (wind nxt n i) (wind nxt n j)).area := by
  unfold mouth
  have h (p : Box) (k : Nat) : (setBack k p).area=p.area := by
    induction k with
    | zero => rfl
    | succ k ih => rw [setBack,←areaTurn,cancel',ih]
  exact h _ _
#print axioms mouthArea

end Ring65
