import Plus.CrownDelay
import Plus.Gate66Mod
import Plus.PrimeCert

/-! Square-free parts of primitive solutions of the base equation. -/
namespace More67
open Poly Narrow
set_option maxHeartbeats 1700000
variable {x y z q a b c : Nat}

def Sq (x : Nat) : Prop := ∃ r : Nat,x=r^2

theorem strip (h : 0<a) (s : Sq (a^2*x)) : Sq x := by
  obtain ⟨r,e⟩ := s
  obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show a^2 ∣ r^2 from ⟨x,e.symm⟩)
  rw [Nat.mul_pow] at e
  exact ⟨w,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos h) e⟩

theorem firstPrime (h : 1<x) : ∃q,IsPrime q ∧ q∣x := by
  obtain ⟨p,⟨l,d⟩,s⟩ := Zig.minimum (P:=fun i => 1<i ∧ i∣x) ⟨x,h,Nat.dvd_refl _⟩
  exact ⟨p,⟨l,fun i a b e => s i b ⟨a,Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) d⟩⟩,d⟩

theorem splitPrime (p : IsPrime q) (d : q∣a*b) : q∣a ∨ q∣b := by
  by_cases h : q∣a
  · exact .inl h
  exact .inr ((Junction.cop p h).dvd_of_dvd_mul_left d)

theorem coreDvd (x : Nat) (hx : 0<x) (small : ∀p, IsPrime p → p∣x → p∣c)
    (sq : ∀p,1<p → ¬p^2∣x) : x∣c := by
  induction x using Nat.strongRecOn generalizing c with
  | ind x ih =>
    by_cases v : 1<x
    · obtain ⟨p,l,d⟩ := firstPrime v
      obtain ⟨z,rfl⟩ := small p l d
      obtain ⟨y,rfl⟩ := d
      have hp := l.1
      have yp : 0<y := Nat.pos_of_mul_pos_left hx
      have lt : y<p*y := by simpa using Nat.mul_lt_mul_of_pos_right hp yp
      apply Nat.mul_dvd_mul_left
      apply ih y lt yp
      · intro r f g
        have t := small r f (Nat.dvd_trans g (Nat.dvd_mul_left _ _))
        rcases splitPrime f t with a|a
        · exact False.elim (sq r f.1 (by rw [Nat.pow_two];exact Nat.mul_dvd_mul a g))
        exact a
      exact fun r h d => sq r h (Nat.dvd_trans d (Nat.dvd_mul_left _ _))
    rw [show x=1 by omega]
    exact Nat.one_dvd _

theorem core (h : 0<x) (s : Sq (x*y*c))
    (shared : ∀q, IsPrime q → q∣x → q∣y → q∣c) :
    ∃r w,r∣c ∧ x=r*w^2 := by
  obtain ⟨r,⟨w,e⟩,m⟩ := Zig.minimum (P:=fun r => ∃w,x=r*w^2) ⟨x,1,by simp⟩
  have l : 0<r ∧ 0<w := by
    by_cases j : r=0 ∨ w=0
    · rcases j with d|d <;> simp [d] at e <;> omega
    omega
  have free (p : Nat) (hp : 1<p) (d : p^2∣r) : False := by
    obtain ⟨z,rfl⟩ := d
    have z0 : 0<z := Nat.pos_of_mul_pos_left l.1
    have v : 1<p^2 := by rw [Nat.pow_two];exact Nat.lt_of_le_of_lt (by omega : 1≤p) (by simpa using Nat.mul_lt_mul_of_pos_right hp (by omega : 0<p))
    exact m z (by simpa using Nat.mul_lt_mul_of_pos_right v z0) ⟨p*w,by rw [e];grind⟩
  refine ⟨r,w,coreDvd r l.1 ?_ free,e⟩
  have u : Sq (r*y*c) := strip l.2 (by rw [show w^2*(r*y*c)=x*y*c by rw [e];grind];exact s)
  obtain ⟨g,fg⟩ := u
  intro p hp d
  by_cases a : p∣c
  · exact a
  have b : ¬ p∣y := fun f => a (shared p hp (by rw [e];exact Nat.dvd_trans d (Nat.dvd_mul_right _ _)) f)
  have j : p∣g := by
    have k : p∣g*g := by rw [←Nat.pow_two,←fg];exact Nat.dvd_trans (Nat.dvd_trans d (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
    exact (splitPrime hp k).elim id id
  have k : p^2 ∣ r*y*c := by rw [fg];exact (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr j
  exact False.elim (free p hp.1 (((Junction.cop hp b).pow_left 2).dvd_of_dvd_mul_right
    (((Junction.cop hp a).pow_left 2).dvd_of_dvd_mul_right k)))

def small : List Nat := [1,2,3,6]
def large : List Nat := small ++ small.map (prime * ·)

theorem smallD (d : x∣6) : x∈small := by
  have : x≤6 := Nat.le_of_dvd (by decide) d
  have hd : ∀i∈List.range 7,i∣6 → i∈small := by decide
  exact hd _ (List.mem_range.mpr (by omega)) d

theorem largeD (d : x∣6*prime) : x∈large := by
  obtain ⟨r,s,a,b,rfl⟩ := Nat.dvd_mul.mp d
  have e := Nat.le_of_dvd (show 0<prime by decide) b
  have f : 0<s := Nat.pos_of_dvd_of_pos b (by decide)
  apply List.mem_append.mpr
  rcases (show s=1 ∨ s=prime by
    by_cases l : 1<s ∧ s<prime
    · exact False.elim (prime_ok.2 s l.1 l.2 (Nat.mod_eq_zero_of_dvd b))
    omega) with rfl|rfl
  · exact .inl (by simpa using smallD a)
  exact .inr (List.mem_map.mpr ⟨r,smallD a,Nat.mul_comm _ _⟩)
end More67
