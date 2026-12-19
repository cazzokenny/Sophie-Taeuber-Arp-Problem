import Plus.DoubleCount
import Plus.Four
open Poly
namespace Fork
set_option maxHeartbeats 1800000

theorem largeNotSmall {p : Nat} (hp : IsPrime p) (a : 5≤p) : ¬3∣p :=
  fun h => hp.2 3 (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mp h)

theorem smallFree {p d : Nat} (hp : IsPrime p) (a : 5≤p) (l : 1≤d) (u : d≤3) :
    Junction.Free (d*p) := by
  intro t v
  by_cases b : t≤1
  · exact b
  obtain ⟨q,h,r⟩ := Thin.factor t (by omega)
  have g := Nat.dvd_trans (Nat.mul_dvd_mul r r) (by rwa [Nat.pow_two] at v : t*t∣d*p)
  by_cases z : q∣p
  · have w := Nat.le_of_dvd (by omega : 0<p) z
    have x : q=p := by
      by_cases k : q=p
      · exact k
      exact False.elim (hp.2 q h.1 (by omega) (Nat.dvd_iff_mod_eq_zero.mp z))
    subst q
    rw [Nat.mul_comm d p] at g
    have := Nat.le_of_dvd (by omega : 0<d) (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p) g)
    omega
  have m := (Junction.cop h z).pow_left 2
  rw [Nat.pow_two] at m
  have e := Nat.le_of_dvd (by omega : 0<d) (m.dvd_of_dvd_mul_right g)
  have := Nat.mul_le_mul h.1 h.1
  omega

theorem primeMultiples {p d : Nat} (hp : IsPrime p) (a : 5≤p) (l : 1≤d) (u : d≤3) :
    Admits (d*p) ↔ d*p=14 := by
  have w := smallFree hp a l u
  have z : d*p=p ∨ d*p=2*p ∨ d*p=3*p := by
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with h|h|h <;> rw [h] <;> omega
  have g : 2≤d*p := by omega
  refine ⟨?_,fun t => (criterion g w).mpr (.inr (.inr t))⟩
  rintro ⟨h,x,y,b,e⟩
  rcases (doubleY (by omega) w b).mp e with ⟨U,V,M,r,s,t,f,m1,m2,_⟩|v
  · have j : Pair (d*p) U V M := ⟨by omega,r,t,f,m1,m2⟩
    have n := largeNotSmall hp a
    by_cases o : d*p=3*p
    · obtain ⟨b,c,y1,z1,j1⟩ := threeCase j (by omega)
      have m : p=b*c := by omega
      have e1 := Nat.mul_lt_mul_of_pos_left z1 (show 0<b by omega)
      rw [Nat.mul_one] at e1
      exact False.elim (hp.2 b y1 (by omega) (Nat.dvd_iff_mod_eq_zero.mp ⟨_,m⟩))
    have s1 : d*p=p ∨ d*p=2*p := by omega
    have s2 : ¬3∣d*p := by omega
    have t1 := blocks j s2 s1
    have t2 := blocks (show Pair (d*p) V U M from
      ⟨r,by omega,by omega,by rw [Nat.mul_comm];exact f,m2,m1⟩) s2 s1
    have d1 : p∣U*V := ⟨d*M,by rw [f];grind⟩
    exact False.elim (t2 ((Junction.cop hp t1).dvd_of_dvd_mul_left d1))
  · have t := v.2.2.2
    have m : 7∣p := by omega
    have g1 := Nat.le_of_dvd (show 0<p by omega) m
    have g2 : p=7 := by
      by_cases i : p=7
      · exact i
      exact False.elim (hp.2 7 (by decide) (by omega) (Nat.dvd_iff_mod_eq_zero.mp m))
    omega
end Fork
