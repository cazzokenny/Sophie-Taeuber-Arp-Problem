import Plus.CubicRoot
open Peel
namespace Three
set_option maxHeartbeats 2000000
def B : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => B n k+B n (k+1)

theorem row (n k : Nat) : (k+1)*B n (k+1)+k*B n k=n*B n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [B]
  | succ n ih =>
    cases k with
    | zero =>
      have a := ih 0
      simp only [B] at a ⊢;grind
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      simp only [B];grind

theorem down (n k : Nat) : (k+1)*B (n+1) (k+1)=(n+1)*B n k := by
  rw [B];have := row n k;grind
theorem across (n k : Nat) : (n+1)*B (n+1) k=k*B (n+1) k+(n+1)*B n k := by
  have a := row (n+1) k
  rw [down] at a;omega
theorem step (n : Nat) : (n+1)*B (2*(n+1)) (n+1)=2*(2*n+1)*B (2*n) n := by
  rw [show 2*(n+1)=2*n+1+1 by omega,down]
  have h := across (2*n) n
  grind

def L (n : Nat) := 2*(B (2*n) n:Rat)/2^(2*n)
theorem power (n : Nat) : L n*2^(2*n)=2*(B (2*n) n:Rat) := by
  unfold L;apply Rat.div_mul_cancel
  have : (0:Rat)<2^(2*n) := Rat.pow_pos (by decide)
  grind
theorem advance (n : Nat) : L (n+1)*(2*(n:Rat)+2)=L n*(2*n+1) := by
  have a := congrArg (fun i : Nat => (i:Rat)) (step n)
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at a
  have b := power (n+1)
  rw [show 2*(n+1)=2*n+1+1 by omega,Rat.pow_succ,Rat.pow_succ,show 2*n+1+1=2*(n+1) by omega] at b
  have c := power n
  apply canc (show (0:Rat)<2^(2*n) by exact Rat.pow_pos (by decide))
  grind
#print axioms advance
end Three
