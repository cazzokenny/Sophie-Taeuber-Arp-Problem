import Plus.RectSpans
open Contact Poly Peel
namespace Rect.Census
open Slope
set_option maxHeartbeats 1200000
variable {xs : List Box} {q : Nat} {e : Box}

theorem debt (p : IsPrime q) (a : e.w*e.h=1) (b : e.b<e.t) :
    small q (unit q 0 1 e.flip-weight id (window q 0 1 0) e) q := by
  classical
  have z : e.h≠0 := by unfold Box.h;grind
  by_cases s : across q 1 e
  · have y := s.1;have t := s.2
    have d : unit q 0 1 e.flip-weight id (window q 0 1 0) e=0 := by
      unfold across at s;unfold unit weight window
      change (if full q 0 1 e.flip then (1:Rat) else 0)-e.w*(_-_)=0
      change inside q 0 1 e.b at y;change inside q 0 1 e.t at t
      rw [if_pos s,if_pos y,if_pos t];unfold Box.h at a;grind
    rw [d];exact small.zero _ _
  by_cases r : crosses q 0 1 e.flip
  · have c : ¬small q e.h 1 := crossing r
    have v := strictRatio p c (by decide) z
    rw [Rat.div_def,Rat.one_mul] at v
    have i := (delta (inside.center q 0 1) e.t).sub (delta (inside.center q 0 1) e.b)
    unfold small at i;rw [show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one] at i
    have eq : e.w=e.h⁻¹ := by
      apply canc (show 0<e.h by unfold Box.h;grind)
      rw [a,Rat.inv_mul_cancel _ z]
    apply (O.mul i v).neg.change
    unfold across at s;unfold unit weight;rw [if_neg s,←eq];dsimp only [id];unfold Box.w;grind
  have y : ¬inside q 0 1 e.b := fun u => r ⟨.inl u,s⟩
  have t : ¬inside q 0 1 e.t := fun u => r ⟨.inr u,s⟩
  unfold across at s;unfold unit weight window
  rw [if_neg s,if_neg y,if_neg t,show (0:Rat)-0=0 by grind,Rat.mul_zero,show (0:Rat)-0=0 by grind]
  exact small.zero _ _

theorem oneOff (p : IsPrime q) (h : proper xs) (l : xs.length<q)
    (r : total xs (weight id (window q 0 1 0))=(xs.length:Rat)-1) :
    tally xs (across q 1)+1=xs.length := by
  have g : small q ((tally xs (across q 1):Rat)-total xs (weight id (window q 0 1 0))) q := by
    rw [proj,←counted]
    have z : total (xs.map Box.flip) (unit q 0 1)=total xs (fun e => unit q 0 1 e.flip) :=
      by simp [total,Function.comp_def]
    rw [z,←minus];unfold small;rw [Rat.mul_comm,←times]
    apply O.totalList
    intro e he;have j := h _ he
    exact (debt p j.2.2.2.2 j.2.2.2.1).change (by grind)
  rw [r] at g
  have m : tally xs (across q 1)≤xs.length := List.length_filter_le _ _
  have k : tally xs (across q 1)<xs.length := by
    by_cases a : tally xs (across q 1)=xs.length
    · rw [a,show (xs.length:Rat)-(xs.length-1)=1 by grind] at g
      exact False.elim (improper p g)
    omega
  let n := xs.length-(tally xs (across q 1)+1)
  have z := congrArg (fun a : Nat => (a:Rat))
    (show n+tally xs (across q 1)+1=xs.length by unfold n;omega)
  dsimp only at z;rw [Rat.natCast_add,Rat.natCast_add,show ((1:Nat):Rat)=1 by decide] at z
  have w : small q n (↑(q^1:Nat)) := by
    rw [Nat.pow_one];apply O.change (O.neg g);grind
  have d : q∣n := by simpa using payPower p w
  by_cases a : 0<n
  · have := Nat.le_of_dvd a d;unfold n at *;omega
  unfold n at a;omega
#print axioms oneOff
end Rect.Census
