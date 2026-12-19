import Plus.NarBasic
open Poly
namespace Narrow
set_option maxHeartbeats 1800000
variable {p : Nat} {n X Y j k i : Int}

theorem twiceUnit (hp : IsPrime p) (lp : 11≤p) (l : 0<n) (w : n<p) :
    (2*n^2).natAbs.Coprime (p:Int).natAbs := by
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact ((Trap.primeUnit hp (show 0<(2:Int).natAbs by decide) (by omega)).mul_right
    ((Trap.primeUnit hp (show 0<n.natAbs by omega) (by omega)).pow_right 2)).symm

theorem separate (hp : IsPrime p) (lp : 11≤p) (l : 0<n) (w : n<p)
    (J : 0<j) (small : 3*j<n) (e : X*Y=18*j*p*n^2)
    (f : (3*X-Y)*(12*p*k+2*n^2-X-Y)=72*i*p*n^2) :
    ((p:Int)∣X ∧ (p:Int)∣2*n^2-Y) ∨ ((p:Int)∣Y ∧ (p:Int)∣2*n^2-X) := by
  have z : ¬((p:Int)∣X ∧ (p:Int)∣Y) := by
    rintro ⟨⟨a,h⟩,⟨b,t⟩⟩
    have u : (p:Int)∣2*n^2*(3*(3*j)) :=
      ⟨a*b,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by rw [h,t] at e;grind)⟩
    have g := Zig.remove hp (tiny lp (by decide : (0:Int)<3) (by decide))
      (Zig.removeC (twiceUnit hp lp l w).symm u)
    have := Int.le_of_dvd (show 0<3*j by omega) g
    omega
  have d : (p:Int)∣X*Y := ⟨18*j*n^2,by grind⟩
  have c : (p:Int)∣(3*X-Y)*(12*p*k+2*n^2-X-Y) := ⟨72*i*n^2,by grind⟩
  have q : ¬(p:Int)∣3*X-Y := by
    intro h
    by_cases t : (p:Int)∣X
    · have s := Int.dvd_sub (Int.dvd_mul_of_dvd_right t : (p:Int)∣3*X) h
      rw [show 3*X-(3*X-Y)=Y by grind] at s
      exact z ⟨t,s⟩
    have g := Zig.remove hp t d
    have s := Int.dvd_add h g
    rw [show 3*X-Y+Y=3*X by grind] at s
    exact t (Zig.remove hp (tiny lp (by decide : (0:Int)<3) (by decide)) s)
  obtain ⟨v,g⟩ := Zig.remove hp q c
  by_cases r : (p:Int)∣X
  · obtain ⟨u,h⟩ := r
    exact .inl ⟨⟨u,h⟩,⟨v-12*k+u,by grind⟩⟩
  obtain ⟨u,h⟩ := Zig.remove hp r d
  exact .inr ⟨⟨u,h⟩,⟨v-12*k+u,by grind⟩⟩
end Narrow
