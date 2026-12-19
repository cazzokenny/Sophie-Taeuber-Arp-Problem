import Plus.SmallSloping
open Poly Junction
namespace Few
set_option maxHeartbeats 1700000

theorem halfY {m : Nat} (l : 2≤m) (r : m≤5) :
    ¬Trap.FullY (2*m) m 1 2 := by
  rintro ⟨s,t,i,j,a,b,p,q,_,J,_,⟨_,e,f⟩|⟨u,e,f⟩⟩
  · rw [Rat.natCast_mul,Rat.natCast_ofNat] at e f
    exact levelY (j:=j) l r a b e (by grind)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at e f
  exact slopedY (i:=i) (q:=2-t) l r J a (by grind) (by grind) (by grind) (by grind)

theorem noMiddle {x : Rat} {m i : Nat} {c : Int} (l : 2≤m) (r : m≤5)
    (p : 0<x) (q : x<2) (d : (c=0 ∧ x<1) ∨ c=1)
    (e : m*x^2=↑((m:Int)*c+3*i:Int)) : x=1 := by
  obtain ⟨a,b,z,u,h⟩ := squareDen (Rat.le_of_lt p) e
  have g := Nat.le_of_dvd (show 0<m by omega) u
  have v : b≤2 := by
    by_cases w : b≤2
    · exact w
    rw [Nat.pow_two] at g
    have := Nat.mul_le_mul (show 3≤b by omega) (show 3≤b by omega);omega
  have B := Rat.natCast_pos.mpr z
  have A : 0<a := Rat.natCast_pos.mp (by rw [←h];exact Rat.mul_pos p B)
  have y : a<2*b := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_mul,Rat.natCast_ofNat,←h];exact Rat.mul_lt_mul_of_pos_right q B)
  by_cases f : b=1
  · rw [f,show a=1 by omega] at h;simpa using h
  have M : m=4 := by rw [show b=2 by omega] at u;omega
  have E : (m:Int)*a^2=(m*c+3*i)*(b:Int)^2 := Rat.intCast_inj.mp (by
    rw [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_natCast,←h,
        Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,←e];grind)
  rw [M,show b=2 by omega] at E
  rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with w|w|w
  · rw [w] at E;norm_cast at E;omega
  · rw [w,show b=2 by omega] at h;norm_cast at h;grind
  rw [w] at E;norm_cast at E
  have : x<1 := by rcases d with k|k;exact k.2;omega
  rw [w,show b=2 by omega] at h;norm_cast at h;grind

theorem halfBase {m : Nat} (l : 2≤m) (r : m≤5) (t : Rat) (a : 1<t) (b : t<2)
    (i : Nat) (h : m*(t^2-1)=3*(i:Rat)) : False := by
  have := noMiddle (c:=1) (i:=i) l r (by grind) b (.inr rfl) (by
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat];grind)
  grind

theorem halfTip {m : Nat} (l : 2≤m) (r : m≤5) (t : Rat) (a : 0<t) (b : t<1)
    (i : Nat) (h : m*t^2=3*(i:Rat)) : False := by
  have := noMiddle (c:=0) (i:=i) (x:=t) l r a (by grind) (.inl ⟨rfl,b⟩) (by
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat];grind)
  grind
#print axioms halfY
#print axioms halfBase
#print axioms halfTip
end Few
