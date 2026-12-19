import Plus.Ring65Coordinates
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

structure Flags where
  p : Bool
  q : Bool
  r : Bool
  t : Bool
  deriving DecidableEq, Repr

def sign (a b c d : Int) : Flags :=
  ⟨decide (a<0),decide (b<0),decide (c<0),decide (d<0)⟩
def sq (x : Bool) (v : Int) : Int := if x then v^2 else 0

theorem signed (v : Int) : sq (decide (v<0)) v=negSq v := by
  by_cases h : v<0
  · simp [h,sq,negSq_neg h]
  simp [h,sq,negSq_pos (show 0≤v by omega)]

theorem turnSign (x y : Int) (h : x= -y) : negSq x=y^2-negSq y := by
  rw [h,negSq_flip]
#print axioms signed

end Ring65
