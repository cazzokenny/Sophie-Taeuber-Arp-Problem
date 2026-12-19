import Plus.ZigClear
open Poly
namespace Thin.Cert
set_option maxHeartbeats 1200000
def fast (n x : Nat) : Nat → Nat → Nat
  | 0,_ => 1%n
  | f+1,k =>
    let t := fast n x f (k/2)
    (t*t*(x^(k%2)))%n

theorem fast_ok (n x f k : Nat) (u : k<2^f) : fast n x f k=x^k%n := by
  induction f generalizing k with
  | zero =>
    rw [Nat.pow_zero] at u
    rw [show k=0 by omega,fast,Nat.pow_zero]
  | succ f ih =>
    rw [Nat.pow_succ] at u
    have e : x^k=x^(k/2)*x^(k/2)*x^(k%2) := by
      rw [←Nat.pow_add,←Nat.pow_add,show k/2+k/2+k%2=k by omega]
    rw [fast,ih _ (by omega), e,Nat.mul_mod (x^(k/2)*x^(k/2)) _ n,
      Nat.mul_mod (x^(k/2)) (x^(k/2)) n,←Nat.mul_mod]

variable {q d x : Nat}
theorem noSmall (p : IsPrime q) (u : 1<d) (h : x^q%d=1)
    (v : x%d≠1) (k : Nat) (l : 0<k) (t : k<q) (e : x^k%d=1) : False := by
  obtain ⟨m,⟨z,w⟩,g⟩ := Zig.minimum (P:=fun i => 0<i ∧ x^i%d=1) ⟨k,l,e⟩
  have b : m≤k := by
    by_cases a : k<m
    · exact False.elim (g k a ⟨l,e⟩)
    omega
  have a : x^q%d=x^(q%m)%d := by
    calc
      _ = (x^(q%m)*x^(m*(q/m)))%d := by rw [←Nat.pow_add,Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_mod,Nat.pow_mul,Nat.pow_mod (x^m),w,Nat.one_pow,Nat.mod_eq_of_lt u,
          Nat.mul_one,Nat.mod_mod]
  have y : q%m=0 := by
    by_cases r : q%m=0
    · exact r
    exact False.elim (g _ (Nat.mod_lt q z) ⟨by omega,a.symm.trans h⟩)
  by_cases o : m=1
  · rw [o,Nat.pow_one] at w;exact v w
  exact p.2 m (by omega) (by omega) y

theorem order (p : IsPrime q) (u : 1<d) (h : x^q%d=1) (v : x%d≠1) : q<d := by
  by_cases z : q<d
  · exact z
  have pd : 0<d := by omega
  have b (i : Nat) (l : i<d) : (x^i%d*x^(q-i))%d=1 := by
    rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.pow_add,show i+(q-i)=q by omega,h]
  exfalso
  apply Zig.pigeon (f:=fun i => x^i%d) (fun _ _ => Nat.mod_lt _ pd) _ pd
  · intro i l a
    have y := b i l;rw [a] at y;simp at y
  have aux (i j : Nat) (r : i<j) (l : j<d) (e : x^i%d=x^j%d) : False := by
    have w := b i (by omega)
    rw [e,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.pow_add,
      show j+(q-i)=q+(j-i) by omega,Nat.pow_add,Nat.mul_mod,h,Nat.one_mul,Nat.mod_mod] at w
    exact noSmall p u h v _ (by omega) (by omega) w
  intro i j l r e
  by_cases m : i<j
  · exact False.elim (aux _ _ m r e)
  by_cases n : j<i
  · exact False.elim (aux _ _ n l e.symm)
  omega

theorem certify (n q x : Nat) (p : IsPrime q) (u : 1<n) (g : n≤q*q)
    (z : q<2^32) (c : n.Coprime (x-1)) (h : fast n x 32 q=1) : IsPrime n := by
  rw [fast_ok n x 32 q z] at h
  have f (d : Nat) (l : 1<d) (t : d∣n) : q<d := by
    apply order (x:=x) p l
    · rw [←Nat.mod_mod_of_dvd _ t,h,Nat.mod_eq_of_lt l]
    intro e
    have r : d∣x-1 := by
      refine ⟨x/d,?_⟩
      have a := Nat.mod_add_div x d;rw [e] at a;omega
    have b := Nat.dvd_gcd t r;rw [c] at b
    have := Nat.le_of_dvd (by decide : 0<1) b;omega
  refine ⟨u,?_⟩
  intro d l t j
  have b := f d l (Nat.dvd_iff_mod_eq_zero.mpr j)
  obtain ⟨a,y⟩ := Nat.dvd_iff_mod_eq_zero.mpr j
  have z1 : 1<a := by
    by_cases s : a=0
    · rw [s,Nat.mul_zero] at y;omega
    by_cases s : a=1
    · rw [s,Nat.mul_one] at y;omega
    omega
  have m := f a z1 ⟨d,by rw [y,Nat.mul_comm]⟩
  have v := Nat.mul_lt_mul_of_pos_left m (show 0<d by omega)
  have w := Nat.mul_lt_mul_of_pos_right b (show 0<q by have := p.1;omega)
  omega
end Thin.Cert
