import Plus.TrapPeel
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 2400000

theorem bound {n b : Nat} (l : 0<n) (r : n<25) (e : b^2∣n) : b≤4 := by
  have a := Nat.le_of_dvd l e
  rw [Nat.pow_two] at a
  by_cases t : b≤4
  · exact t
  have f := Nat.mul_le_mul (show 5≤b by omega) (show 5≤b by omega)
  omega

theorem capTest {k a b : Nat} {i : Int} (l : 0<k) (r : k<24)
    (x : b<a) (y : a<2*b) (u : b≤4)
    (h : (k:Int)*((a:Int)^2-b^2)=6*i*b^2) : False := by
  rcases (show b=2 ∨ b=3 ∨ b=4 by omega) with t|t|t
  · rw [t,show a=3 by omega] at h;norm_cast at h;omega
  · rw [t] at h
    rcases (show a=4 ∨ a=5 by omega) with z|z <;> rw [z] at h <;> norm_cast at h <;> omega
  · rw [t] at h
    rcases (show a=5 ∨ a=6 ∨ a=7 by omega) with z|z|z <;> rw [z] at h <;> norm_cast at h <;> omega

theorem capSmall {x : Rat} {k : Nat} {i : Int} (l : 0<k) (r : k<24)
    (p : 0<x) (q : x≤1) (e : (k:Rat)*x*(2+x)=6*i) : x=1 := by
  have h : (k:Rat)*(1+x)^2=↑(6*i+k:Int) := by
    rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast];grind
  obtain ⟨a,b,z,g,t⟩ := squareDen (x:=1+x) (by grind) h
  by_cases s : x<1
  · have B := Rat.natCast_pos.mpr z
    have X : b<a := Rat.natCast_lt_natCast.mp (by
      have := Rat.mul_pos p B;grind)
    have Y : a<2*b := Rat.natCast_lt_natCast.mp (by
      rw [Rat.natCast_mul,Rat.natCast_ofNat]
      have := Rat.mul_lt_mul_of_pos_right s B;grind)
    refine False.elim (capTest (i:=i) l r X Y (bound l (by omega) g) ?_)
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_pow,
      Rat.intCast_ofNat,←t]
    have E := congrArg (fun y : Rat => y*(b:Rat)^2) e;dsimp only at E;grind
  grind

theorem rootTest {k a b : Nat} {i j : Int} (l : 0<k) (r : k≤9) (x : 0<a)
    (y : a<b) (z : b≤4) (g : b^2∣k)
    (e : (k:Int)*((a:Int)^3+a^2*b)=b^2*((8*k-6*j)*a+6*i*b)) : False := by
  have := Nat.le_of_dvd l g
  rcases (show b=2 ∨ b=3 ∨ b=4 by omega) with t|t|t
  · rw [t] at g
    rw [t,show a=1 by omega] at e;norm_cast at e;omega
  · rw [t] at g
    rw [t] at e
    rcases (show a=1 ∨ a=2 by omega) with u|u <;> rw [u] at e <;> norm_cast at e <;> omega
  · rw [t] at this;omega
#print axioms capSmall
#print axioms rootTest
end Few
