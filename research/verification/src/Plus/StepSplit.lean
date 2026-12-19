import Plus.StepSieve
open Poly
namespace Gaps05
set_option maxHeartbeats 1600000

theorem productSplit {a b k s : Nat} (h : a.Coprime b) (w : 0<k)
    (e : k*s^2=a*b) :
    ∃ d f u v : Nat, d*f=k ∧ a=d*u^2 ∧ b=f*v^2 := by
  have x := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul h e
  have y := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul h.symm (e.trans (Nat.mul_comm _ _))
  have q := h.gcd_mul k
  have r : k.gcd a * k.gcd b=k := by
    rw [←q,←e,Nat.gcd_mul_right_right]
  have z : (s^2).gcd a * (s^2).gcd b=s*s := by
    apply Nat.eq_of_mul_eq_mul_left w
    calc
      _ = (k.gcd a * k.gcd b) * ((s^2).gcd a * (s^2).gcd b) := by rw [r]
      _ = (k.gcd a * (s^2).gcd a) * (k.gcd b * (s^2).gcd b) := by ac_rfl
      _ = _ := by rw [x,y,←e,Nat.pow_two]
  have c := h.gcd_both (s^2) (s^2)
  have l := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul c z.symm
  have m := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul c.symm (z.symm.trans (Nat.mul_comm _ _))
  rw [←Nat.pow_two] at l m
  exact ⟨_,_,s.gcd ((s^2).gcd a),s.gcd ((s^2).gcd b),r,by rw [l,x],by rw [m,y]⟩

theorem signedSplit {a b k s : Int} (h : a.natAbs.Coprime b.natAbs)
    (w : 0<k) (l : 0<s) (e : k*s^2=a*b) :
    ∃ d f u v : Int, d*f=k ∧ a=d*u^2 ∧ b=f*v^2 := by
  have t := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow] at t
  obtain ⟨d,f,u,v,c,x,y⟩ := productSplit h (by omega) t
  have k1 : (d:Int)*f=k := by rw [←Int.natCast_mul,c];omega
  have x1 := Int.natAbs_eq_iff.mp x
  have y1 := Int.natAbs_eq_iff.mp y
  have n := Int.mul_pos w (show 0<s^2 by have := Int.mul_pos l l;grind)
  have a1 : a*b>0 := e ▸ n
  rcases x1 with x1|x1 <;> rcases y1 with y1|y1
  · exact ⟨d,f,u,v,k1,by simpa using x1,by simpa using y1⟩
  · have := Int.mul_nonneg (show 0≤a by omega) (show 0≤ -b by omega)
    grind
  · have := Int.mul_nonneg (show 0≤ -a by omega) (show 0≤b by omega)
    grind
  simp only [Int.natCast_mul,Int.natCast_pow] at x1 y1
  exact ⟨-↑d,-↑f,u,v,by grind,by grind,by grind⟩

theorem coreLaw {k : Int} (h : 1≤k) (l : k≤4) :
    0<core k ∧ core k∣6 ∧ ∃ r : Int, 0<r ∧ 6*k=core k*r^2 := by
  have a : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases a with rfl|rfl|rfl|rfl
  · exact ⟨by decide,by decide,1,by decide,by decide⟩
  · exact ⟨by decide,by decide,2,by decide,by decide⟩
  · exact ⟨by decide,by decide,3,by decide,by decide⟩
  exact ⟨by decide,by decide,2,by decide,by decide⟩

theorem divisor6 {a : Int} (h : a∣6) : a∈classes := by
  have k := Int.natAbs_dvd_natAbs.mpr h
  have s := Nat.le_of_dvd (by decide : 0<(6:Int).natAbs) k
  have m : a.natAbs=1 ∨ a.natAbs=2 ∨ a.natAbs=3 ∨ a.natAbs=6 := by
    change a.natAbs ∣ 6 at k
    have f : a.natAbs=0 ∨ a.natAbs=4 ∨ a.natAbs=5 ∨ a.natAbs=1 ∨
      a.natAbs=2 ∨ a.natAbs=3 ∨ a.natAbs=6 := by change a.natAbs≤6 at s;omega
    rcases f with f|f|f|f <;> first | exact f | (rw [f] at k;exfalso;revert k;decide)
  simp [classes];omega
end Gaps05
