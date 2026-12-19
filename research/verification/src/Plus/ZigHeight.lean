import Plus.ZigEven
import Plus.NestedLow
open Poly
namespace Zig
set_option maxHeartbeats 1500000
theorem sq8 (a : Int) : (2∣a ∧ (a^2%8=0 ∨ a^2%8=4)) ∨ (¬2∣a ∧ a^2%8=1) := by
  rw [show a^2=a*a by grind,Int.mul_emod]
  rcases (show a%8=0 ∨ a%8=1 ∨ a%8=2 ∨ a%8=3 ∨ a%8=4 ∨ a%8=5 ∨ a%8=6 ∨ a%8=7 by omega)
    with h|h|h|h|h|h|h|h <;> rw [h] <;> omega

theorem eighth {s a b t Y u v : Int} (w : s=2*t) (h : ¬2∣t)
    (even : 2∣s-a) (height : (s-a)*Y=24*u) (pos : 0<Y)
    (delta : (a^2-b^2)+t^2*Y=8*v) : 4≤Y := by
  have r := (sq8 t).resolve_left (fun k => h k.1)
  have z : (t^2*Y)%8=Y%8 := by rw [Int.mul_emod,r.2,Int.one_mul,Int.emod_emod]
  have f := sq8 a;have g := sq8 b
  by_cases k : 4≤Y
  · exact k
  have l : Y=1 := by omega
  rw [l,Int.mul_one] at height
  have k1 : a^2%8=4 := by
    rw [show a^2=a*a by grind,Int.mul_emod]
    rcases (show a%8=2 ∨ a%8=6 by omega) with q|q <;> rw [q] <;> decide
  omega

theorem drop {a b t : Int} (pt : 0<t) (l : 0<b) (r : b<a) (w : a<2*t)
    (even : 2∣a) (h : t^2∣a^2-b^2) (odd : ¬2∣t) : t<a-b := by
  have p := Int.mul_pos (show 0<a-b by omega) (show 0<a+b by omega)
  have u := Int.mul_lt_mul_of_pos_left w (by omega : 0<a)
  have v := Int.mul_lt_mul_of_pos_right w (by omega : 0<2*t)
  have z := Int.mul_pos l l
  have o := Int.mul_pos pt pt
  have e := Junction.multiples (r:=a^2-b^2) (p:=t^2) (by grind) (by grind) h
  have := parity a;have := parity b;have := parity t
  have eq : a^2-b^2=3*t^2 := by omega
  by_cases k : t<a-b
  · exact k
  have za := Int.mul_lt_mul_of_pos_left w (by omega : 0<2*(a-b))
  have zb := Int.mul_nonneg (show 0≤t-(a-b) by omega) (show 0≤3*t-(a-b) by omega)
  grind

theorem removeC {t a b : Int} (c : t.natAbs.Coprime a.natAbs) (h : t∣a*b) : t∣b := by
  have g := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul] at g
  exact Int.natAbs_dvd_natAbs.mp (c.dvd_of_dvd_mul_left g)

theorem factors {s : Nat} {A : Nat → Int} (hs : 0<s) (r : primitive s A) (g : rule s A) :
    ∃ t : Int, 0<t ∧ t.natAbs.Coprime ((s:Int)-A 0).natAbs ∧
      ((s:Int)=t ∨ ((s:Int)=2*t ∧ ¬2∣t ∧ 2∣(s:Int)-A 0)) := by
  obtain ⟨u,v⟩ := gcd r g
  let a := ((s:Int)-A 0).natAbs
  have z := Nat.gcd_dvd_left s a
  have zz := Nat.pos_of_dvd_of_pos z hs
  by_cases k : s.gcd a=1
  · exact ⟨s,by omega,by simpa [Nat.coprime_iff_gcd_eq_one,a] using k,.inl rfl⟩
  have eq : s.gcd a=2 := by change s.gcd a≤2 at u;omega
  have w := v eq
  obtain ⟨t,e⟩ := z
  rw [eq] at e
  have c : t.Coprime a := by
    have d := Nat.gcd_dvd_left t a
    have m := Nat.dvd_gcd (Nat.dvd_trans d (show t∣s by rw [e];exact Nat.dvd_mul_left t 2)) (Nat.gcd_dvd_right t a)
    rw [eq] at m
    have l := Nat.le_of_dvd (by decide : 0<2) m
    have h := Nat.pos_of_dvd_of_pos d (show 0<t by omega)
    rw [Nat.coprime_iff_gcd_eq_one]
    by_cases p : t.gcd a=2
    · rw [p] at d;omega
    omega
  have b := Nat.gcd_dvd_right s a
  rw [eq] at b
  exact ⟨t,by omega,by simpa [a] using c,.inr ⟨by omega,by omega,Int.natAbs_dvd_natAbs.mp b⟩⟩
end Zig
