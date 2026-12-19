import Plus.More67Risk
namespace More67
open Poly Narrow
set_option maxHeartbeats 1300000
variable {N M c t x u v F o q lo hi top bot w : Nat}

def Earn (x top bits : Nat) : Prop :=
  ∃z,z∣x ∧ 2^bits≤z ∧ z.Coprime 2 ∧ ∀p,IsPrime p → top≤p → ¬p∣z

theorem emptyEarn (x top : Nat) : Earn x top 0 := by
  exact ⟨1,Nat.one_dvd _,Nat.le_refl 1,by decide,fun _ p _ h =>
    (Nat.ne_of_gt p.1) (Nat.eq_one_of_dvd_one h)⟩

theorem Earn.grow (g : Earn x bot w) (l : bot≤top) : Earn x top w := by
  obtain ⟨z,a,b,h,e⟩ := g
  exact ⟨z,a,b,h,fun p r s => e p r (Nat.le_trans l s)⟩

theorem Earn.push {power : Nat} (g : Earn x q w) (d : q∣x)
    (p : IsPrime q) (odd : q%2=1) (l : q<top) (low : 2^power ≤ q) :
    Earn x top (power+w) := by
  obtain ⟨z,a,b,h,e⟩ := g
  have co := Junction.cop p (e q p (Nat.le_refl _))
  refine ⟨q*z,co.mul_dvd_of_dvd_of_dvd d a,?_,?_,?_⟩
  · rw [Nat.pow_add];exact Nat.mul_le_mul low b
  · exact (Junction.cop pTwo (show ¬2∣q by omega)).symm.mul_left h
  intro r k s f
  exact (splitPrime k f).elim (smaller (by have := p.1;omega) (by omega)) (e r k (by omega))

variable (R : Risk N c t x u v F o) (small : M≤N) (big : N≤M+1)
include R small big

theorem Risk.lot {b : Lot} {qs : List Nat} (l : b.start≤t) (r : t≤b.stop)
    (z : Earn x b.lower w) (y : b.lower≤top) (h : review M c b top qs=true) :
    Earn x top (b.power*qs.length+w) := by
  induction qs generalizing top with
  | nil => simp;exact z.grow y
  | cons q qs ih =>
    rw [review] at h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨p,a⟩,g⟩,d⟩,f⟩,k⟩,s⟩ := h
    have force := R.force small big (q:=q) (by omega) (by omega) k
    simp only [good,Bool.and_eq_true,beq_iff_eq] at k
    rw [List.length_cons,Nat.mul_succ,show b.power*qs.length+b.power+w=
      b.power+(b.power*qs.length+w) by omega]
    exact (ih a s).push force (midPrime_ok k.1.1.1) k.1.1.2 p g

theorem Risk.total {bs : List Lot} (l : lo≤t) (r : t≤hi)
    (ok : approved M c bot top bs=true) :
    Earn x top (score lo hi bs) := by
  induction bs generalizing top with
  | nil => exact emptyEarn _ _
  | cons b bs ih =>
    rw [approved] at ok
    simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨y,k⟩,h⟩,d⟩ := ok
    rw [score]
    split
    · rename_i e
      simp only [Bool.and_eq_true,Nat.ble_eq] at e
      rw [←k]
      exact R.lot small big (by omega : b.start≤t) (by omega) (ih d) y h
    rw [Nat.zero_add];exact (ih d).grow y
end More67
