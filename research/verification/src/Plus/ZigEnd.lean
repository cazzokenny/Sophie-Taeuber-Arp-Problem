import Plus.ZigHeight
open Poly Peel
namespace Zig
set_option maxHeartbeats 1800000
theorem below {a b s p t : Int} (pt : 0<t) (l : 0<b) (r : b<a) (w : a<s)
    (sides : s=t ∨ (s=2*t ∧ ¬2∣t ∧ 2∣s-a))
    (c : t.natAbs.Coprime p.natAbs) (h : t^2∣p*(a^2-b^2)) : 2*(a-b)>s := by
  have m : t^2∣a^2-b^2 := removeC (by rw [Int.natAbs_pow];exact c.pow_left 2) h
  rcases sides with e|⟨e,j,k⟩
  · have u := Int.mul_lt_mul_of_pos_left (show a<t by omega) (by omega : 0<a)
    have v := Int.mul_lt_mul_of_pos_right (show a<t by omega) pt
    have z := Int.mul_pos l l
    have o := Int.mul_pos (show 0<a-b by omega) (show 0<a+b by omega)
    have := Int.le_of_dvd (show 0<a^2-b^2 by grind) m
    grind
  · have := drop pt l r (by omega) (by omega) m j;omega

theorem large {a b s i j t p : Int} (hp : 0<p) (pt : 0<t) (l : 0<s-a) (J : 0<j)
    (c : t.natAbs.Coprime (s-a).natAbs)
    (sides : s=t ∨ (s=2*t ∧ ¬2∣t ∧ 2∣s-a))
    (h : t^2∣p*(a^2-b^2)) (d : p∣t)
    (e : p*(a^2-b^2)*(s-a)=6*s^2*((i+j)*(s-a)-j*s)) :
    p*(s-a)≤6*j*s := by
  obtain ⟨k,v⟩ := h
  have g := Int.mul_pos pt pt
  have y : t^2≠0 := by grind
  have pos := Int.mul_pos J (show 0<s by omega)
  rw [v] at e
  rcases sides with w|⟨w,q,f⟩
  · let U := 6*(i+j)-k
    have m : (s-a)*U=6*j*s := Int.eq_of_mul_eq_mul_left y (by unfold U;rw [w] at e ⊢;grind)
    have u : t∣U := removeC c (by rw [m,w];exact Int.dvd_mul_left _ _)
    have z : 0<U := by
      by_cases z : U≤0
      · have := Int.mul_le_mul_of_nonneg_left z (show 0≤s-a by omega);grind
      omega
    have := Int.mul_le_mul_of_nonneg_right (Int.le_of_dvd z (Int.dvd_trans d u))
      (show 0≤s-a by omega)
    grind
  · let U := 24*(i+j)-k
    have m : (s-a)*U=24*j*s := Int.eq_of_mul_eq_mul_left y (by unfold U;rw [w] at e ⊢;grind)
    have u : t∣U := removeC c (by rw [m,w];exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_left _ _))
    obtain ⟨Y,Y1⟩ := Int.dvd_trans d u
    have z : 0<Y := by
      by_cases z : Y≤0
      · have g1 := Int.mul_le_mul_of_nonneg_left z (show 0≤p by omega)
        have g2 := Int.mul_le_mul_of_nonneg_left (show U≤0 by grind) (show 0≤s-a by omega)
        grind
      omega
    obtain ⟨L,L1⟩ := d
    have m1 : (s-a)*Y=24*(j*(2*L)) := by
      apply Int.eq_of_mul_eq_mul_left (show p≠0 by omega)
      rw [w,L1,Y1] at m;rw [w,L1];grind
    have delta : a^2-b^2+t^2*Y=8*(3*(i+j)*L*t) := by
      apply Int.eq_of_mul_eq_mul_left (show p≠0 by omega)
      unfold U at Y1
      rw [L1] at v ⊢;grind
    have l4 := eighth w q f m1 z delta
    have b1 := Int.mul_le_mul_of_nonneg_left l4 (show 0≤p by omega)
    have b2 := Int.mul_le_mul_of_nonneg_right (show 4*p≤U by grind) (show 0≤s-a by omega)
    grind
end Zig
