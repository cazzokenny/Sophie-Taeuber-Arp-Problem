import Plus.Balls
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1300000
def tests (t b u v z r : Rat) := ∀ q, IsPrime q → ∀ a,
  O q (test q a 0*u+test q a t*v+test q a b*z+test q a 1*r)
variable {q : Nat} {t b u v z r : Rat}
theorem distinct (hp : IsPrime q) (h : tests t b u v z r)
    (lt : ¬ball q 0 t) (rt : ¬ball q t 1) : O q u ∨ O q v := by
  by_cases g : ball q 0 b
  · have w : ¬ball q t b := fun a => lt (ballTrans g (ballSymm a))
    have l : ¬ball q t 0 := fun a => lt (ballSymm a)
    have x := h q hp t
    simp only [test,if_neg rt,if_neg w,if_neg l,if_pos (ballSelf _ _)] at x
    exact .inr (x.change (by grind))
  have x := h q hp 0
  simp only [test,if_neg lt,if_neg g,if_neg (separate hp),if_pos (ballSelf _ _)] at x
  exact .inl (x.change (by grind))

theorem factor (n : Nat) (u : 1<n) : ∃ q, IsPrime q ∧ q∣n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ a, 1<a ∧ a<n ∧ n%a=0
    · obtain ⟨a,l,r,w⟩ := h
      obtain ⟨q,h,d⟩ := ih _ r l
      exact ⟨q,h,Nat.dvd_trans d (Nat.dvd_iff_mod_eq_zero.mpr w)⟩
    exact ⟨n,⟨u,fun i l r w => h ⟨_,l,r,w⟩⟩,Nat.dvd_refl _⟩

theorem whole {x : Rat} (u : 0<x) (h : ∀ q, IsPrime q → O q x) :
    ∃ a : Nat, x=a := by
  obtain ⟨a,d,p,g,e⟩ := Junction.reduced (Rat.le_of_lt u)
  by_cases l : 1<d
  · obtain ⟨q,t,w⟩ := factor d l
    have m : q^1∣a := O.divides (h q t) (by rw [Rat.mul_comm];exact e : (d:Rat)*x=a) (by simpa using w)
    rw [Nat.pow_one] at m
    have v := Nat.dvd_gcd m w
    rw [g] at v
    have := Nat.le_of_dvd (by decide : 0<1) v;have := t.1;omega
  rw [show d=1 by omega] at e
  exact ⟨a,by simpa using e⟩

theorem control {p D k : Nat} {δ : Rat} (s : (p:Rat)*δ=D)
    (h : tests t b (-(k:Rat)-δ*(1-t)) (δ*t) z r) :
    ∀ q, IsPrime q → O q (D*t) := by
  intro q hp
  have a := O.natural q D
  by_cases l : ball q 0 t
  · exact a.mul ((ballO hp l).change (by grind))
  by_cases v : ball q t 1
  · have m : O q 1 := by simpa using O.natural q 1
    exact a.mul ((m.sub (ballO hp v)).change (by grind))
  rcases distinct hp h l v with f|f
  · have w := (O.natural q p).mul (f.add (O.natural q k))
    exact (a.add w).change (by rw [←s];grind)
  · exact ((O.natural q p).mul f).change (by rw [←s];grind)
end Thin
