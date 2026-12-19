import Std
namespace Frames39.Spread
set_option maxHeartbeats 1400000

/-- A gap between two successive nonnegative levels. The other occurrence
    lies among their partners. The two lambdas are connectivity ranks. -/
structure Gap where
  width : Nat
  high : Nat
  low : Nat
def span (L : List Gap) := (L.map Gap.width).sum
def cost (L : List Gap) := (L.map (fun g => g.width*(g.high+g.low))).sum
def skipped (L : List Gap) := (L.filter (fun g => g.high+g.low==0)).length
def sorted (L : List Gap) := L.Pairwise (fun g h => h.width≤g.width)

theorem dropStep (L : List Gap) (n w : Nat) (h : ∀ g∈L,g.width≤w) :
    span (L.drop n)≤w+span (L.drop (n+1)) := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp [span]
    | cons x t =>
      have := h x (by simp)
      simp only [span,List.drop_zero,List.drop_succ_cons,List.map_cons,List.sum_cons];omega
  | succ n ih =>
    cases L with
    | nil => simp [span]
    | cons x t =>
      simp only [List.drop_succ_cons];exact ih t (fun y m => h y (by simp [m]))

/-- Discarding the n largest gaps is at least as effective as discarding
    the at most n gaps with two zero connectivity coefficients. -/
theorem trim (L : List Gap) (s : sorted L) (n : Nat) (m : skipped L≤n) :
    span (L.drop n)≤cost L := by
  induction L generalizing n with
  | nil => simp [cost,span]
  | cons x t ih =>
    obtain ⟨h,u⟩ := List.pairwise_cons.mp s
    rw [show cost (x::t)=x.width*(x.high+x.low)+cost t by simp [cost]]
    by_cases k : x.high+x.low=0
    · have e : skipped (x::t)=skipped t+1 := by simp [skipped,k]
      cases n with
      | zero => omega
      | succ n =>
        rw [List.drop_succ_cons]
        have := ih u n (by omega);omega
    have e : skipped (x::t)=skipped t := by simp [skipped,show ¬(x.high=0 ∧ x.low=0) by omega]
    have p : x.width≤x.width*(x.high+x.low) := by
      have := Nat.mul_le_mul_left x.width (show 1≤x.high+x.low by omega);omega
    have q := ih u n (by omega)
    cases n with
    | zero =>
      rw [List.drop_zero] at q ⊢
      rw [show span (x::t)=x.width+span t by simp [span]];omega
    | succ n =>
      rw [List.drop_succ_cons]
      have := dropStep t n x.width h;omega

theorem paired (L : List Gap) (eq : ∀ g∈L,g.high=g.low)
    (ns : ∀ g∈L,0<g.high+g.low) : 2*span L≤cost L := by
  induction L with
  | nil => simp [cost,span]
  | cons x t ih =>
    have e := eq x (by simp);have u := ns x (by simp)
    have f := ih (fun g m => eq g (by simp [m])) (fun g m => ns g (by simp [m]))
    have a := Nat.mul_le_mul_left x.width (show 2≤x.high+x.low by omega)
    simp only [span,cost,List.map_cons,List.sum_cons] at *;omega
#print axioms trim
end Frames39.Spread
