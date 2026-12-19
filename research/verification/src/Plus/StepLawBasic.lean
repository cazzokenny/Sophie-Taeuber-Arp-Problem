import Plus.StepEight
open Poly Peel Gaps05 Guill05 Density05
namespace Curve05
set_option maxHeartbeats 1000000

theorem timesEq {x y z : Rat} (n : x≠0) (h : y*x=z*x) : y=z := by
  have q := (zeroProduct (show x*(y-z)=0 by grind)).resolve_left n
  grind

theorem prodNZ {x y : Rat} (h : x≠0) (k : y≠0) : x*y≠0 :=
  fun e => (zeroProduct e).elim h k

def polar (A B a b : Rat) := a^2+a*b+b^2+(A+B)*(a+b)+A*B

structure Smooth (A B : Rat) : Prop where
  nzA : A≠0
  nzB : B≠0
  sep : A≠B

structure Node (A B : Rat) where
  x : Rat
  y : Rat
  onCurve : On A B x y

variable {A B : Rat} {p : Nat} {i j : Int}
theorem smooth (h : Parameters p i j) : Smooth (left p i) (right p i j) := by
  have e := shifts h
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast] at e
  unfold left right
  constructor <;> grind

theorem Smooth.regular (s : Smooth A B) {x : Rat} (e : On A B x 0) :
    polar A B x x≠0 := by
  unfold polar
  rcases (rootList e).mp rfl with rfl|rfl|rfl
  · have := prodNZ s.nzA s.nzB;grind
  · have := prodNZ s.nzA (show A-B≠0 by have := s.sep;grind);grind
  have := prodNZ s.nzB (show B-A≠0 by have := s.sep;grind);grind

namespace Node
variable {P Q : Node A B}

def pt (P : Node A B) := Point.affine P.x P.y P.onCurve
def neg (P : Node A B) : Node A B := ⟨P.x,-P.y,by
  have e := P.onCurve;unfold On at *;grind⟩
@[ext] theorem equal (e : P.x=Q.x) (f : P.y=Q.y) : P=Q := by
  cases P;cases Q;congr

theorem back (P : Node A B) : P.neg.neg=P := by
  exact equal rfl (by show - -P.y=P.y;grind)

theorem alternatives (h : P.x=Q.x) : P=Q ∨ Q=P.neg := by
  have e := P.onCurve
  have f := Q.onCurve
  unfold On at *
  rcases zeroProduct (show (P.y-Q.y)*(P.y+Q.y)=0 by grind) with z|z
  · exact .inl (equal h (by grind))
  exact .inr (equal h.symm (by show Q.y= -P.y;grind))
end Node
end Curve05
