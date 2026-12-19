import Plus.More67Binom
namespace More67
open Poly Narrow
set_option maxHeartbeats 1400000
variable {h q t n i j x y : Nat}

theorem pTwo : IsPrime 2 := ⟨by decide,by intro a b c;omega⟩

theorem fallPos (e : 2*t≤h+1) : 0<fall h t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih => rw [fall];exact Nat.mul_pos (ih (by omega)) (by omega)

theorem fallMul (f : q∣h-2*i) (l : i<t) : q∣fall h t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [fall]
    by_cases z : i=t
    · subst i;exact Nat.dvd_mul_left_of_dvd f _
    exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem fallFree (p : IsPrime q) (h₁ : ∀i,i<t → ¬q∣h-2*i) : ¬q∣fall h t := by
  induction t with
  | zero =>
    rw [fall];intro e;exact (Nat.ne_of_gt p.1) (Nat.eq_one_of_dvd_one e)
  | succ t ih =>
    rw [fall];intro e
    exact (splitPrime p e).elim (ih (fun i hi => h₁ i (by omega))) (h₁ t (by omega))

theorem fallOdd (o : h%2=1) (e : 2*t≤h+1) : ¬2∣fall h t := by
  apply fallFree pTwo
  intro i j;omega

theorem facMono (h : i≤j) : fac i∣fac j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.dvd_refl _
  | succ j ih =>
    by_cases g : i=j+1
    · rw [g];exact Nat.dvd_refl _
    rw [fac];exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem halfFac (n : Nat) : 2^(n/2)*fac (n/2)∣fac n := by
  apply Nat.dvd_trans _ (facMono (i:=2*(n/2)) (by omega))
  rw [fullSplit]
  exact Nat.dvd_mul_right _ _

def levels : Nat → Nat → Nat
  | 0,_ => 0
  | r+1,t => t/2 + levels r (t/2)

theorem levelFac (r t : Nat) : 2^levels r t ∣ fac t := by
  induction r generalizing t with
  | zero => exact Nat.one_dvd _
  | succ r ih =>
    rw [levels,Nat.pow_add]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (ih _)) (halfFac _)

def strength (t : Nat) := t+levels 7 t

theorem strengthLower (t : Nat) : 255*t≤128*strength t+896 := by
  simp only [strength,levels];omega

theorem strongEven (n t : Nat) : 2^strength t ∣ fall (2*n) t := by
  rw [evenEq,downEq,strength,Nat.pow_add]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right_of_dvd (levelFac 7 t) _)

theorem consumption (u : ¬2^(i+1)∣y) (h : 2^j∣x*y) : 2^j∣2^i*x := by
  induction j generalizing i y with
  | zero => exact Nat.one_dvd _
  | succ j ih =>
    by_cases e : 2∣y
    · obtain ⟨b,rfl⟩ := e
      cases i with
      | zero => exact False.elim (u (Nat.dvd_mul_right _ _))
      | succ i =>
        rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm]
        apply Nat.mul_dvd_mul_right
        apply ih (y:=b)
        · intro d;apply u
          rw [Nat.pow_succ, Nat.mul_comm _ 2]
          exact Nat.mul_dvd_mul_left _ d
        rw [Nat.pow_succ,show x*(2*b)=x*b*2 by ac_rfl] at h
        exact Nat.dvd_of_mul_dvd_mul_right (by decide) h
    exact Nat.dvd_mul_left_of_dvd (((Junction.cop pTwo e).pow_left (j+1)).dvd_of_dvd_mul_right h) _

theorem apartFactor (f : q∣x)
    (lt : x<y+q) (gt : y<x+q) (ne : x≠y) : ¬q∣y := by
  intro h
  rcases Nat.lt_or_gt_of_ne ne with b|b
  · have := Nat.le_of_dvd (by omega : 0<y-x) (Nat.dvd_sub h f);omega
  have := Nat.le_of_dvd (by omega : 0<x-y) (Nat.dvd_sub f h);omega

theorem adjacent {o : Nat} (p : IsPrime q) (hu : 2*t≤2*n)
    (a : o+1=2*n ∨ o=2*n+1) (m : 2*t<q)
    (d : q∣2*n-2*i) (l : i<t) : ¬q∣fall o t := by
  apply fallFree p
  intro j r
  exact apartFactor d (by omega) (by omega) (by omega)
end More67
