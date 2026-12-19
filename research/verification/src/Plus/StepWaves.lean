import Plus.StepPascal
open Poly
namespace Gaps05
set_option maxHeartbeats 1200000
variable {p : Nat}
theorem powers (a : Int) (n : Nat) :
    pas n (fun j => a^j) = (a+1)^n := by
  induction n with
  | zero => simp [pas]
  | succ n ih =>
    rw [pas,Int.pow_succ (a+1),←ih]
    have e : (fun j : Nat => a^j + a^(j+1)) = fun j => (a+1)*a^j := by
      funext j;rw [Int.pow_succ];grind
    rw [e,scalar,Int.mul_comm]

theorem fermatNat (hp : IsPrime p) (a : Nat) :
    (p:Int) ∣ (a:Int)^p-a := by
  induction a with
  | zero =>
    simp only [Int.natCast_zero]
    have := hp.1
    rw [show p=p-1+1 by omega,Int.pow_succ,Int.mul_zero,Int.sub_zero]
    exact Int.dvd_zero _
  | succ n ih =>
    have t := freshman hp (fun j => (n:Int)^j)
    rw [powers,Int.pow_zero] at t
    exact Zig.viaD (Int.dvd_add t ih) (by rw [Int.natCast_succ];grind)

theorem fermat (hp : IsPrime p) (odd : p%2=1) (a : Int) (h : ¬(p:Int)∣a) :
    (p:Int) ∣ (a^2)^(p/2)-1 := by
  have u := fermatNat hp a.natAbs
  have k : (p:Int) ∣ a^p-a := by
    rcases Int.natAbs_eq a with e|e
    · rwa [←e] at u
    have j := Int.dvd_neg.mpr u
    rwa [e,Int.neg_pow,odd,Int.pow_one,show (-1:Int)*(↑a.natAbs:Int)^p - -↑a.natAbs =
        -((↑a.natAbs:Int)^p-↑a.natAbs) by grind]
  apply Zig.remove hp h
  apply Zig.viaD k
  rw [←Int.pow_mul,Int.mul_sub,Int.mul_one,Int.mul_comm a,←Int.pow_succ,
    show (2*(p/2)).succ=p by omega]

def sine4 (k : Nat) : Int :=
  if k%4=1 then 1 else if k%4=3 then -1 else 0
def sine6 (k : Nat) : Int :=
  if k%6=1 ∨ k%6=2 then 1 else if k%6=4 ∨ k%6=5 then -1 else 0

theorem wave4 (j : Nat) : sine4 j+sine4 (j+2) = 0*sine4 (j+1) := by
  unfold sine4;split <;> split <;> (try split) <;> (try split) <;> omega
theorem wave6 (j : Nat) : sine6 j+sine6 (j+2) = 1*sine6 (j+1) := by
  unfold sine6;split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem wave (f : Nat → Int) (c : Int) (e : ∀ j, f j+f (j+2)=c*f (j+1))
    (n j : Nat) :
    pas (2*n+1) (fun i => f (j+i)) = (2+c)^n*(f (j+n)+f (j+n+1)) := by
  induction n generalizing j with
  | zero => simp [pas]
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,pas,pas]
    have t : (fun i => f (j+i)+f (j+(i+1))+(f (j+(i+1))+f (j+(i+1+1)))) =
        fun i => (2+c)*f (j+1+i) := by
      funext i
      rw [show j+1+i=j+i+1 by omega,←Nat.add_assoc,←Nat.add_assoc]
      have := e (j+i)
      grind
    rw [t,scalar,ih,Int.pow_succ,show j+1+n=j+(n+1) by omega]
    grind

theorem transform (hp : IsPrime p) (odd : p%2=1)
    (f : Nat → Int) (c : Int) (e : ∀ j, f j+f (j+2)=c*f (j+1)) :
    (p:Int) ∣ (2+c)^(p/2)*(f (p/2)+f (p/2+1))-(f 0+f p) := by
  have t := wave f c e (p/2) 0
  simp only [Nat.zero_add,show 2*(p/2)+1=p by omega] at t
  rw [←t];exact freshman hp f
end Gaps05
