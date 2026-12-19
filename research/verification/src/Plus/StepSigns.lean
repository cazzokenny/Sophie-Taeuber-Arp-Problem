import Plus.StepWaves
open Poly
namespace Gaps05
set_option maxHeartbeats 1800000
variable {p : Nat}

def two (r : Nat) : Int := if r%8=1 ∨ r%8=7 then 1 else -1
def three (r : Nat) : Int := if r%12=1 ∨ r%12=11 then 1 else -1
def minus (r : Nat) : Int := if r%4=1 then 1 else -1
def sign (r : Nat) (d : Int) :=
  (if d<0 then minus r else 1) * (if d%2=0 then two r else 1) *
    (if d%3=0 then three r else 1)

theorem reduceWave (a b c : Int) (h : (p:Int) ∣ a*b-c) (u : b*b=1) :
    (p:Int) ∣ a-c*b := by
  apply Zig.viaD (Int.dvd_mul_of_dvd_right (b:=b) h)
  rw [Int.mul_sub,show b*(a*b)=a*(b*b) by grind,u];grind

theorem twoLaw (hp : IsPrime p) (odd : p%2=1) :
    (p:Int) ∣ (2:Int)^(p/2)-two (p%24) := by
  have h := transform hp odd _ _ wave4
  have a : sine4 (p/2)+sine4 (p/2+1)=1 ∨ sine4 (p/2)+sine4 (p/2+1)= -1 := by
    unfold sine4;split <;> split <;> (try split) <;> (try split) <;> omega
  have e : (sine4 0+sine4 p)*(sine4 (p/2)+sine4 (p/2+1))=two (p%24) := by
    have s : sine4 0=0 := rfl
    rw [s,Int.zero_add]
    unfold two sine4
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      (try split) <;> omega
  rw [←e];apply reduceWave _ _ _ (by simpa only [Int.add_zero] using h)
  rcases a with z|z <;> rw [z] <;> decide

theorem threeLaw (hp : IsPrime p) (odd : p%2=1) (u : p%3≠0) :
    (p:Int) ∣ (3:Int)^(p/2)-three (p%24) := by
  have h := transform hp odd _ _ wave6
  have a : sine6 (p/2)+sine6 (p/2+1)=1 ∨ sine6 (p/2)+sine6 (p/2+1)= -1 := by
    unfold sine6;split <;> split <;> (try split) <;> (try split) <;> omega
  have e : (sine6 0+sine6 p)*(sine6 (p/2)+sine6 (p/2+1))=three (p%24) := by
    have s : sine6 0=0 := rfl
    rw [s,Int.zero_add]
    unfold three sine6
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      (try split) <;> omega
  rw [←e];apply reduceWave _ _ _ h
  rcases a with z|z <;> rw [z] <;> decide

theorem multi {a b c d : Int} (u : (p:Int)∣a-b) (v : (p:Int)∣c-d) :
    (p:Int) ∣ a*c-b*d :=
  Zig.viaD (Int.dvd_add (Int.dvd_mul_of_dvd_right (b:=c) u) (Int.dvd_mul_of_dvd_right (b:=b) v)) (by grind)

theorem unitLaws (hp : IsPrime p) (lp : 11≤p) :
    p%2=1 ∧ p%3≠0 := by
  have := hp.2 2 (by decide) (by omega)
  have := hp.2 3 (by decide) (by omega)
  omega

def classes : List Int := [1,2,3,6,-1,-2,-3,-6]

theorem symbol (hp : IsPrime p) (lp : 11≤p) {d : Int} (hd : d∈classes) :
    (p:Int) ∣ d^(p/2)-sign (p%24) d := by
  obtain ⟨o,k⟩ := unitLaws hp lp
  have a := twoLaw hp o
  have b := threeLaw hp o k
  have c : (p:Int) ∣ (6:Int)^(p/2)-two (p%24)*three (p%24) := by
    rw [show (6:Int)=2*3 by decide,Int.mul_pow];exact multi a b
  have m : (p:Int) ∣ (-1:Int)^(p/2)-minus (p%24) := by
    rw [Int.neg_pow,Int.one_pow,Int.mul_one]
    unfold minus;split
    · rw [show p/2%2=0 by omega,Int.pow_zero,Int.sub_self];exact Int.dvd_zero _
    rw [show p/2%2=1 by omega,Int.pow_one,Int.sub_self];exact Int.dvd_zero _
  have n := multi m c
  rw [←Int.mul_pow,show (-1:Int)*6= -6 by decide,←Int.mul_assoc] at n
  have x := multi m a
  have y := multi m b
  rw [←Int.mul_pow,show (-1:Int)*2= -2 by decide] at x
  rw [←Int.mul_pow,show (-1:Int)*3= -3 by decide] at y
  simp [classes] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [sign,Int.one_pow] <;> assumption
end Gaps05
