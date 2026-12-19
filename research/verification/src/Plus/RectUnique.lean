import Plus.RectLevels
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 950000
variable {j i n H t : Nat} {b a : Rat} {f : Nat → Nat} {ts : List Box}
theorem combine (f : Nat → Nat) (i j n : Nat) :
    chain f i (j+n)=chain f i j*chain f (i+j) n := by
  induction j generalizing i with
  | zero => simp [chain]
  | succ j ih =>
    rw [show j+1+n=j+n+1 by omega,chain,chain,ih]
    grind

theorem contradictionCount (z : t≤H+1) (eq : ¬(2:Nat)^(H+1)∣chain f 0 n)
    (ij : i<j) (jn : j≤n)
    (l : (2:Nat)^(H+1)∣chain f 0 (i+1)*2^t) (r : (2:Nat)^t∣chain f j (n-j)) : False := by
  have m : 2^(H+1-t)∣chain f 0 (i+1) := by
    rw [show H+1=H+1-t+t by omega,Nat.pow_add] at l
    obtain ⟨w,k⟩ := l
    exact ⟨w,Nat.mul_right_cancel (Nat.pow_pos (by decide : 0<2)) (by rw [k];grind)⟩
  have g : 2^(H+1-t)∣chain f 0 j := by
    have e := combine f 0 (i+1) (j-(i+1))
    rw [show i+1+(j-(i+1))=j by omega] at e
    rw [e];exact Nat.dvd_trans m (Nat.dvd_mul_right _ _)
  have v := Nat.mul_dvd_mul g r
  rw [←Nat.pow_add,show H+1-t+t=H+1 by omega] at v
  have d := combine f 0 j (n-j);rw [Nat.zero_add,show j+(n-j)=n by omega] at d
  exact eq (by rw [d];exact v)

def possible (f : Nat → Nat) (n H t i : Nat) :=
  i<n ∧ (2:Nat)^t∣chain f i (n-i) ∧ (2:Nat)^(H+1)∣chain f 0 (i+1)*2^t
instance (f : Nat → Nat) (n H t i : Nat) : Decidable (possible f n H t i) := by
  unfold possible;infer_instance

theorem unique (z : t≤H) (eq : ¬(2:Nat)^(H+1)∣chain f 0 n)
    (l : possible f n H t i) (r : possible f n H t j) : i=j := by
  obtain ⟨a,b,c⟩ := l;obtain ⟨d,e,g⟩ := r
  by_cases y : i<j
  · exact False.elim (contradictionCount (by omega) eq y (by omega) c e)
  by_cases x : j<i
  · exact False.elim (contradictionCount (by omega) eq x (by omega) g b)
  omega

theorem chosen (h : Level a b H) (g : rule 2 ts f a b ts.length) (u : t≤H) (v : 0<t)
    (eq : ¬(2:Nat)^(H+1)∣chain f 0 ts.length) (m : possible f ts.length H t i) :
    count 2 0 (b*power t) ts=i := by
  obtain ⟨l,r⟩ := upper h g u v
  exact unique u eq ⟨l,r,lower h g u v⟩ m
end Rect.Census
