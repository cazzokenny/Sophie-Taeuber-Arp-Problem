import Plus.SmallNine
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1600000
variable {m i j : Nat} {s t q : Rat}

theorem halfFree (l : 2≤m) (u : m≤5) (n : m≠4) : Free m := by
  intro b h
  have y := bound (by omega) (by omega) h
  have z := Nat.le_of_dvd (show 0<m by omega) h
  rcases (show b≤1 ∨ b=2 ∨ b=3 ∨ b=4 by omega) with k|k|k|k
  · exact k
  all_goals rw [k] at h z;omega

theorem levelY (l : 2≤m) (u : m≤5) (a : 0<s) (v : s<1)
    (p : 2*m*(1-s)*t=3*(i:Rat)) (b : m*s*(2*t+s)=3*(j:Rat)) : False := by
  have e : m*s^2*(1-s)=3*(j-((i:Rat)+j)*s) := by
    have y := congrArg (fun z : Rat => z*s) p
    have w := congrArg (fun z : Rat => z*(1-s)) b
    dsimp only at y w;grind
  by_cases n : m=4
  · obtain ⟨x,r,h,k⟩ := Trap.denominator (x:=2*s) (k:=1) (m:=2)
      (i:=-3*(i+j:Int)) (j:=6*j) (by grind) (by simp;grind)
      (by intro d g;have y := Nat.eq_one_of_dvd_one g;rw [Nat.pow_two] at y
          by_cases t : d≤1;exact t;have := Nat.mul_le_mul (show 2≤d by omega) (show 2≤d by omega);omega)
      (by rw [n,Rat.natCast_ofNat] at e
          simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_neg,
            Rat.intCast_ofNat,Rat.natCast_ofNat];grind)
    rw [n,Rat.natCast_ofNat] at e
    rw [show x=1 by omega] at k
    have h1 : 2*s=1 := by simpa using k
    have f : 3*((j:Int)-i)=1 := Rat.intCast_inj.mp (by
      simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast,Rat.intCast_sub]
      have := congrArg (fun z : Rat => ((i:Rat)+j)*z) h1;dsimp only at this;grind)
    omega
  obtain ⟨x,r,h,_⟩ := Trap.denominator (k:=m) (m:=1) (i:=-3*(i+j:Int)) (j:=3*j)
    a (by simpa) (halfFree l u n) (by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_neg,
        Rat.intCast_ofNat,Rat.natCast_ofNat];grind)
  omega
#print axioms levelY
end Few
