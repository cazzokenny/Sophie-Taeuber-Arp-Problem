import Plus.Separated
open Poly
namespace Shapes10
set_option maxHeartbeats 1100000
def AtPower (p m j : Nat) := ∃ k, m=p^j*k ∧ ¬p∣k
variable {p q m n j k : Nat}

theorem AtPower.divides (h : AtPower p m j) : p^j ∣ m := by
  obtain ⟨u,f,_⟩ := h;exact ⟨_,f⟩

theorem AtPower.lift (h : AtPower p m j) (k : Nat) : AtPower p (p^k*m) (k+j) := by
  obtain ⟨u,rfl,d⟩ := h
  exact ⟨u,by rw [Nat.pow_add,Nat.mul_assoc],d⟩

theorem AtPower.mul (hp : IsPrime p) (h : AtPower p m j) (g : AtPower p n k) :
    AtPower p (m*n) (j+k) := by
  obtain ⟨u,rfl,d⟩ := h
  obtain ⟨v,rfl,f⟩ := g
  exact ⟨u*v,by rw [Nat.pow_add];grind,fun a => f ((Junction.cop hp d).dvd_of_dvd_mul_left a)⟩

theorem AtPower.bound (hp : IsPrime p) (h : AtPower p m j) (d : p^k∣m) : k≤j := by
  by_cases u : k≤j
  · exact u
  obtain ⟨r,rfl,f⟩ := h
  have w := Nat.dvd_trans (Nat.pow_dvd_pow p (show j+1≤k by omega)) d
  rw [Nat.pow_succ] at w
  have := hp.1
  exact False.elim (f (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega : 0<p)) w))

theorem AtPower.unique (hp : IsPrime p) (h : AtPower p m j) (g : AtPower p m k) : j=k :=
  Nat.le_antisymm (g.bound hp h.divides) (h.bound hp g.divides)

theorem atZero (f : ¬p∣m) : AtPower p m 0 := ⟨m,by simp,f⟩

theorem primeOther (hp : IsPrime p) (hq : IsPrime q) (d : q≠p) : ¬q∣p := by
  intro g
  have v := Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hp.1) g
  exact hp.2 q hq.1 (by omega) (Nat.dvd_iff_mod_eq_zero.mp g)

theorem AtPower.adjoin (hp : IsPrime p) (hq : IsPrime q) (d : q≠p)
    (h : AtPower q m j) (k : Nat) : AtPower q (p^k*m) j := by
  have c := (Junction.cop hq (primeOther hp hq d)).pow_right k
  have a : ¬ q ∣ p^k := by
    intro b
    have r := Nat.dvd_gcd (Nat.dvd_refl q) b
    rw [c] at r
    exact Junction.nondiv (by decide) hq.1 r
  simpa using AtPower.mul hq (atZero a) h

theorem powerExists (hp : IsPrime p) (hm : 0<m) : ∃ j, AtPower p m j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : p∣m
    · obtain ⟨v,rfl⟩ := h
      have w : 0<v := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left v p) hm
      have l : v<p*v := by simpa using Nat.mul_lt_mul_of_pos_right hp.1 w
      obtain ⟨i,g⟩ := ih v l w
      exact ⟨1+i,by simpa using g.lift 1⟩
    exact ⟨0,atZero h⟩

theorem peelPower (hp : IsPrime p) (hm : 0<m) (d : p∣m) :
    ∃ j u, 0<j ∧ 0<u ∧ u<m ∧ m=p^j*u ∧ ¬p∣u := by
  obtain ⟨j,t⟩ := powerExists hp hm
  have a : 1≤j := t.bound hp (by simpa using d : p^1∣m)
  obtain ⟨u,e,v⟩ := t
  have pc := hp.1
  have l : 0<u := Nat.pos_of_dvd_of_pos (show u∣m from ⟨_,by rw [Nat.mul_comm,e]⟩) hm
  have b : 1<p^j := Nat.lt_of_lt_of_le pc (by simpa using Nat.pow_le_pow_right (by omega : 0<p) a)
  exact ⟨j,u,a,l,by rw [e];simpa using Nat.mul_lt_mul_of_pos_right b l,e,v⟩

theorem allPowers (hm : 0<m) (f : ∀ p, IsPrime p → ∀ j, AtPower p m j → p^j∣n) :
    m∣n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m=1
    · simp [e]
    obtain ⟨p,hp,d⟩ := Thin.factor m (by omega)
    obtain ⟨j,u,l,s,a,r,t⟩ := peelPower hp hm d
    have v := f p hp j ⟨u,r,t⟩
    have w : u∣n := by
      apply ih u a s
      intro q hq k b
      by_cases g : q=p
      · subst q
        rw [b.unique hp (atZero t)];simp
      apply f q hq
      rw [r];exact b.adjoin hp hq g j
    rw [r];exact ((Junction.cop hp t).pow_left j).mul_dvd_of_dvd_of_dvd v w
end Shapes10
