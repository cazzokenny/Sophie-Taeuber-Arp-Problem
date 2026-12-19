import Plus.DoubleY
open Poly Contact Peel
namespace Fork
set_option maxHeartbeats 1400000
def Pair (k a b m : Nat) :=
  0<a ∧ 0<b ∧ a+b≤k ∧ a*b=k*m ∧ a%3=m%3 ∧ b%3=m%3
def Composite (n : Nat) := ∃ a b, 1<a ∧ 1<b ∧ n=a*b
def TwoOdd (k : Nat) := ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧
    2<p ∧ 2<q ∧ p≠q ∧ p∣k ∧ q∣k
def Criterion (k : Nat) := (3∣k ∧ Composite (k/3)) ∨ (¬3∣k ∧ TwoOdd k) ∨ k=14

variable {k a b m n r s : Nat}

theorem splitProduct (g : 0<n) (l : n∣a*b) (d : ¬n∣a) (e : ¬n∣b) : Composite n := by
  obtain ⟨r,s,x,y,z⟩ := Nat.dvd_mul.mp l
  have c := Nat.pos_of_dvd_of_pos (show r∣n from ⟨s,z.symm⟩) g
  have w := Nat.pos_of_dvd_of_pos (show s∣n from ⟨r,by rw [Nat.mul_comm,z]⟩) g
  by_cases u : r=1
  · rw [u,Nat.one_mul] at z;rw [z] at y;exact False.elim (e y)
  by_cases v : s=1
  · rw [v,Nat.mul_one] at z;rw [z] at x;exact False.elim (d x)
  exact ⟨r,s,by omega,by omega,z.symm⟩

theorem threeCase (h : Pair k a b m) (u : 3∣k) : Composite (k/3) := by
  obtain ⟨l,r,s,w,t,z⟩ := h
  have f : 3∣a*b := by rw [w];exact Nat.dvd_trans u (Nat.dvd_mul_right _ _)
  have g : (a%3*(b%3))%3=0 := by rw [←Nat.mul_mod];omega
  have e : a%3=0 := by
    rw [show b%3=a%3 by omega] at g
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with y|y|y <;> rw [y] at g <;> omega
  obtain ⟨A,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr e
  obtain ⟨B,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show b%3=0 by omega)
  obtain ⟨M,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show m%3=0 by omega)
  obtain ⟨c,rfl⟩ := u
  have e1 : A*B=c*M := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<9);grind
  rw [show 3*c/3=c by omega]
  exact splitProduct (by omega) (show c∣A*B from ⟨_,e1⟩)
    (Junction.nondiv (by omega) (by omega)) (Junction.nondiv (by omega) (by omega))

theorem blocks (h : Pair k a b m) (v : ¬3∣k) (q : k=n ∨ k=2*n) : ¬n∣a := by
  obtain ⟨l,r,s,w,t,z⟩ := h
  intro p
  have f := Nat.le_of_dvd l p
  obtain ⟨u,e⟩ := p
  have g : a=n := by
    by_cases b : u=0
    · rw [b,Nat.mul_zero] at e;omega
    by_cases j : u=1
    · rw [j,Nat.mul_one] at e;omega
    have := Nat.mul_le_mul_left n (show 2≤u by omega);rw [Nat.mul_comm n 2] at this;omega
  have d : k=2*n := by omega
  have y : b=2*m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<n by omega)
    rw [g,d] at w;grind
  omega

theorem oddFactors (f : Junction.Free k) (o : ¬2∣n) (u : n∣k) (c : Composite n) : TwoOdd k := by
  obtain ⟨r,s,a,b,y⟩ := c
  obtain ⟨p,h,z⟩ := Thin.factor r a
  obtain ⟨q,j,w⟩ := Thin.factor s b
  have l : p∣n := by rw [y];exact Nat.dvd_trans z (Nat.dvd_mul_right _ _)
  have t : q∣n := by rw [y];exact Nat.dvd_trans w (Nat.dvd_mul_left _ _)
  have eq : p≠q := by
    intro e
    subst q
    have g := f p (Nat.dvd_trans (show p^2∣n by
      rw [y,Nat.pow_two];exact Nat.mul_dvd_mul z w) u)
    have := h.1;omega
  have l1 : p≠2 := by intro e;rw [e] at l;omega
  have l2 : q≠2 := by intro e;rw [e] at t;omega
  have := h.1;have := j.1
  exact ⟨p,q,h,j,by omega,by omega,eq,Nat.dvd_trans l u,Nat.dvd_trans t u⟩

theorem oddPart (f : Junction.Free k) : ∃ n, ¬2∣n ∧ (k=n ∨ k=2*n) := by
  by_cases u : 2∣k
  · obtain ⟨n,rfl⟩ := u
    exact ⟨n,fun h => (by have := f 2 (by omega);omega),.inr rfl⟩
  exact ⟨k,u,.inl rfl⟩

theorem needs (f : Junction.Free k) (g : Pair k a b m) : Criterion k := by
  by_cases u : 3∣k
  · exact .inl ⟨u,threeCase g u⟩
  obtain ⟨n,o,e⟩ := oddPart f
  have h : n∣k := by rcases e with rfl|rfl;exact Nat.dvd_refl _;exact Nat.dvd_mul_left _ _
  have r : Pair k b a m := by unfold Pair at *;rw [Nat.mul_comm b];grind
  have t : n∣a*b := Nat.dvd_trans h ⟨m,g.2.2.2.1⟩
  exact .inr (.inl ⟨u,oddFactors f o h (splitProduct (by omega) t (blocks g u e) (blocks r u e))⟩)
end Fork
