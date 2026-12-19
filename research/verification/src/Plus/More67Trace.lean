import Plus.More67Ratio
namespace More67
open Narrow Count15
set_option maxHeartbeats 1300000
variable {t h k r q a b : Nat}

def Family (k : Nat) := ∀ c,1≤c → c≤3 → Closed ((k-3)/2) c
def Safe (k h : Nat) :=
  ∀t,2*t≤h → ¬Six prime (num k h t) (den h t)
def Complete (k : Nat) := Safe k (k-3) ∧ Safe k (k-2) ∧ Safe k (k-1)

theorem excludeY (family : Family k) (kp : 4≤k) (cap : k≤1700000)
    (start : k-3≤h ∧ h<k) (p : 2*t≤h) (early : Clear true k h 0 192) :
    NoY (num k h t) (den h t) := by
  by_cases z : t<192
  · exact early t (by omega) z
  intro j l v root
  have wk : num k h t≤k*den h t := Nat.mul_le_mul_left _ (fallLe _ _)
  obtain ⟨u,w,D,E,A⟩ := toApex (numPos (by omega) p) (denPos p) wk cap l v root
  obtain ⟨n,rfl|rfl⟩ : ∃n,h=2*n ∨ h=2*n+1 := ⟨h/2,by omega⟩
  · exact family j l (by omega) n t _ _ _ D _ (by omega) (by omega)
      (by omega) (evenRisk (by omega) cap (by omega) (by omega) A)
  exact family (j+1) (by omega) (by omega) n t _ _ _ E _ (by omega) (by omega)
    (by omega) (oddRisk (by omega) cap (by omega) A)

theorem numUnit (kp : 0<k) (cap : k<prime) (a : h<k) (p : 2*t≤h) :
    ¬prime∣num k h t := by
  intro e
  have u : ¬prime∣fall (h-1) t := fallFree prime_ok
    (fun i l => smaller (by omega) (by omega))
  exact (splitPrime prime_ok e).elim (smaller kp cap) u

theorem avoidEven (u : 0<a) (e : a%2=0) (o : q%2=1) (g : a<2*q) : ¬q∣a := by
  rintro ⟨k,rfl⟩
  by_cases l : 2≤k
  · have := Nat.mul_le_mul_left q l;rw [Nat.mul_comm q 2] at this;omega
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp at * <;> omega

def Middle (h r q : Nat) : Prop :=
  (h%2=1 ∧ r=1) ∨
  (h%2=0 ∧ 0<r ∧ q=h-1-2*(r-1) ∧ h<2*q ∧ blocker q=true)

theorem excludeB (kp : 4≤k) (cap : k≤1700000)
    (start : h<k) (p : 2*t≤h) (early : Clear false k h 0 r) (m : Middle h r q) :
    NoB (num k h t) (den h t) := by
  by_cases z : t<r
  · exact early t (by omega) z
  have g := numUnit (by omega : 0<k) (by unfold prime;omega) start p
  have l := denPos p
  intro i j il ih jl jh
  rcases m with ⟨o,w⟩|⟨e,w,f,y,v⟩
  · have u : 2∣num k h t := Nat.dvd_mul_left_of_dvd
      (fallMul (i:=0) (by omega : 2∣h-1-2*0) (by omega)) _
    exact evenBase (numPos (by omega) p) l g u (fallOdd o (by omega)) il ih jl jh
  have u : q∣num k h t := Nat.dvd_mul_left_of_dvd
    (fallMul (i:=r-1) (by rw [←f];exact Nat.dvd_refl _) (by omega)) _
  have c := v
  simp only [blocker,Bool.and_eq_true,beq_iff_eq] at c
  have b : ¬q∣den h t := fallFree (bigPrime_ok c.1.1)
    (fun a d => avoidEven (by omega) (by omega) c.1.2 (by omega))
  exact oddBase l g u b v il ih jl jh

theorem noSix (g : NoY a b) (b₁ : NoB a b) : ¬Six prime a b := by
  rintro (⟨j,h,l,e⟩|⟨i,j,x,y,h,l,e⟩)
  · apply g j.toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤j)];exact e
  apply b₁ i.toNat j.toNat (by omega) (by omega) (by omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤i),Int.toNat_of_nonneg (by omega : 0≤j)];exact e

theorem safe (family : Family k) (kp : 4≤k) (cap : k≤1700000)
    (start : k-3≤h ∧ h<k) (y : Clear true k h 0 192)
    (b : Clear false k h 0 r) (m : Middle h r q) : Safe k h :=
  fun _ p => noSix (excludeY family kp cap start p y) (excludeB kp cap start.2 p b m)
end More67
