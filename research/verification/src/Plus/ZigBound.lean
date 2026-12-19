import Plus.ZigEquations
open Poly Peel
namespace Zig
set_option maxHeartbeats 1600000
variable {p n s i j : Nat} {A : Nat → Int} {x : Nat → Rat} {V : Rat}

theorem endpoint (hp : IsPrime p) (big : 11≤p)
    (hn : 1≤n) (z : Scaled x n s A) (f : Step p (x 0) (x 0) (x 1) V i j) (J : 0<j)
    (xx : x 0<1) (lo : 0<x 1) (gt : x 1<x 0) (g : rule s A) :
    (p∣s → 1≤2*V) ∧
    (¬p∣s → 1<2*(x 0-x 1) ∧ 2∣s ∧ 2∣A 0 ∧ ¬2∣A 1) := by
  have ps := z.pos
  have P : (0:Int)<p := by omega
  have S : (0:Int)<s := by omega
  have h := z.atI (by omega : 0≤n)
  have b := z.atI hn
  have r := h.lt (one s) S xx
  have l := b.pos S lo
  have k := b.lt h S gt
  obtain ⟨t,pt,c,w⟩ := factors ps z.prim g
  obtain ⟨e,y⟩ := f.endpoint h b
  have ts : t∣(s:Int) := by
    rcases w with q|q
    · rw [q];exact Int.dvd_refl _
    · rw [q.1];exact Int.dvd_mul_left _ _
  have m : t^2∣(p:Int)*(A 0^2-A 1^2) := by
    apply removeC (a:=s-A 0) (by rw [Int.natAbs_pow];exact c.pow_left 2)
    rw [Int.mul_comm,e]
    have a : t^2∣(s:Int)^2 := by
      obtain ⟨b,z1⟩ := ts;exact ⟨b^2,by rw [z1];grind⟩
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right a)
  constructor
  · intro d
    have div : (p:Int)∣t := by
      have u := Int.ofNat_dvd.mpr d
      rcases w with q|⟨q,_⟩
      · rwa [q] at u
      rw [q] at u
      exact remove hp (a:=2) (fun e => Junction.nondiv (by decide : 0<2) (by omega : 2<p)
        (Int.natAbs_dvd_natAbs.mpr e)) u
    have a := large P pt (by omega) (by omega : (0:Int)<j) c w m div e
    have v := Rat.intCast_le_intCast.mpr a
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_natCast] at v
    have q := castPos (show 0<(s:Int)-A 0 by omega)
    rw [Rat.intCast_sub,Rat.intCast_natCast] at q
    exact Rat.le_of_mul_le_mul_right (by rw [Rat.intCast_natCast] at y;grind)
      (Rat.mul_pos (Rat.natCast_pos.mpr (by omega : 0<p)) q)
  · intro d
    have c1 : t.natAbs.Coprime (p:Int).natAbs := by
      simp only [Int.natAbs_natCast]
      apply Nat.Coprime.symm
      exact Junction.cop hp (fun u => d (Int.ofNat_dvd.mp
        (Int.dvd_trans (Int.natAbs_dvd_natAbs.mp u) ts)))
    have a := below pt l k r w c1 m
    have d1 := Rat.intCast_lt_intCast.mpr a
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at d1
    rw [h,b] at d1
    refine ⟨small (castPos S) (by grind),?_⟩
    have m1 : t^2∣(A 0^2-A 1^2) := removeC (by rw [Int.natAbs_pow];exact c1.pow_left 2) m
    have j1 := Int.mul_pos (show 0<A 0-A 1 by omega) (show 0<A 0+A 1 by omega)
    have j2 := Int.mul_lt_mul_of_pos_left r (by omega : 0<A 0)
    have j3 := Int.mul_lt_mul_of_pos_right r S
    have j4 := Int.mul_pos l l
    have j5 : 0<A 0^2-A 1^2 := by grind
    have j6 : A 0^2-A 1^2<(s:Int)^2 := by grind
    rcases w with w|⟨w,o,even⟩
    · have := Int.le_of_dvd j5 m1;rw [w] at j6;omega
    rw [w] at j6
    have v := Junction.multiples j5 (show A 0^2-A 1^2<4*t^2 by grind) m1
    have := parity (A 0);have := parity (A 1);have := parity t
    omega
end Zig
