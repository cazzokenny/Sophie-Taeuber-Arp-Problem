import Plus.StepLawUnits
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1700000
variable {q n : Nat} {a b c d x : Int}

def AllPowers (q : Nat) (d a : Int) := ∀ n : Nat, ∃ x : Int, (q:Int)^n ∣ a-d*x^2

theorem trivialRoot (q : Nat) (d : Int) : AllPowers q d 0 :=
  fun _ => ⟨0,by simp⟩

theorem multiply (q : Nat) (u v : Int) (h : AllPowers q d a) :
    AllPowers q (u*d) (u*a*v^2) := by
  intro n
  obtain ⟨x,k,e⟩ := h n
  exact ⟨x*v,u*k*v^2,by grind⟩

theorem liftOdd (p : IsPrime q) (l : 2<q) (u : ¬(q:Int)∣d) (v : ¬(q:Int)∣a)
    (z : ∃ x : Int, (q:Int)∣a-d*x^2) : AllPowers q d a := by
  intro m
  suffices ∀ k : Nat, ∃ x : Int, (q:Int)^(k+1)∣a-d*x^2 by
    obtain ⟨x,r⟩ := this m
    exact ⟨x,Int.dvd_trans (powerDiv _ (by omega)) r⟩
  intro k
  induction k with
  | zero => simpa only [Nat.zero_add,Int.pow_one] using z
  | succ k ih =>
    obtain ⟨x,r,e⟩ := ih
    have g : ¬(q:Int)∣x := by
      intro y
      have t : (q:Int)∣d*x^2 := Int.dvd_mul_of_dvd_right (by
        rw [show x^2=x*x by grind];exact Int.dvd_mul_of_dvd_left y)
      exact v (Zig.viaD (Int.dvd_add (Int.dvd_trans (baseDiv (by omega : 0<k+1)) ⟨r,e⟩) t) (by grind))
    obtain ⟨w,f,h⟩ := solve p (unitMul p (unitMul p
      (smallUnit (a:=2) (by decide) (by omega)) u) g) r
    refine ⟨x+(q:Int)^(k+1)*w,-f-d*(q:Int)^k*w^2,?_⟩
    rw [Int.pow_succ _ (k+1)]
    rw [Int.pow_succ] at e ⊢
    grind

theorem liftTwo (u : d%2=1) (e : a%8=d%8) : AllPowers 2 d a := by
  have step (k : Nat) : ∃ x : Int, x%2=1 ∧ (2:Int)^(k+3)∣a-d*x^2 := by
    induction k with
    | zero => exact ⟨1,by decide,by rw [show (2:Int)^(0+3)=8 by decide,show d*1^2=d by grind];omega⟩
    | succ k ih =>
      obtain ⟨x,o,r,t⟩ := ih
      have b : d*x%2=1 := by rw [Int.mul_emod,u,o];decide
      have g : 2∣r-d*x*r := by
        rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod (d*x),b];omega
      obtain ⟨j,f⟩ := g
      refine ⟨x+2^(k+2)*r,?_,j-d*2^k*r^2,?_⟩
      · have w : (2:Int)∣2^(k+2)*r := Int.dvd_mul_of_dvd_left
          (baseDiv (q:=2) (by omega : 0<k+2))
        omega
      simp only [Int.pow_succ] at t ⊢
      grind
  intro n
  obtain ⟨x,_,k⟩ := step n
  exact ⟨x,Int.dvd_trans (powerDiv _ (by omega)) k⟩
end Local05
