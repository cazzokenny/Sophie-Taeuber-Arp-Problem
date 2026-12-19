import AreaProgram
import Plus.FiveMod
namespace Sparse97
set_option maxHeartbeats 1200000

theorem trimNZ {a : Frac} (v : a.2≠0) : (trim a).2≠0 := by
  unfold trim
  dsimp only
  split
  · intro h
    dsimp only at h
    apply v
    rw [←Int.ediv_mul_cancel (divides a.2 a.1).1,h,Int.zero_mul]
  exact v

theorem updateNZ {a : Frac} (v : a.2≠0) (b c : Int) (m : Mono) (f : Pol) :
    (update a b c m f).2≠0 := by
  unfold update
  split
  · exact v
  exact Int.mul_ne_zero (by assumption) v

theorem reduceNZ (B : Rows) {a : Frac} (v : a.2≠0) (n : Nat) :
    (reduce B n a).2≠0 := by
  induction n generalizing a with
  | zero => exact trimNZ v
  | succ n ih =>
    rw [reduce];split
    · exact trimNZ v
    apply ih
    dsimp only;split
    · exact trimNZ (updateNZ v _ _ _ _)
    exact updateNZ v _ _ _ _

/-- Compute A(H) by Horner's rule while reducing each intermediate
polynomial. The second component also tracks every clearing of denominators. -/
def horner (B : Rows) (H : Pol) : List Int → Frac
 | [] => ([],1)
 | c::cs =>
   let a := horner B H cs
   reduce B 32768 (add (const (c*a.2)) (times H a.1),a.2)

variable {x : Point} {B : Rows} {H : Pol} {l : List Int}
theorem hornerOk (h : zeroAt x B) (l : List Int) :
    Represents x (horner B H l) (Five.val (val x H) l) ∧ (horner B H l).2≠0 := by
  induction l with
  | nil => simp [Represents,horner,val,Five.val]
  | cons c l ih =>
    rw [horner,Five.val]
    have q : Represents x
        (add (const (c*(horner B H l).2)) (times H (horner B H l).1),(horner B H l).2)
        ((c:Rat)+val x H*Five.val (val x H) l) := by
      refine ⟨?_,fun e => (ih.2 e).elim⟩
      simp only [addValue,constValue,Rat.intCast_mul,timesValue,ih.1.1];grind
    refine ⟨reduceOk h q _,?_⟩
    apply reduceNZ
    exact ih.2

theorem vanished (h : zeroAt x B) (e : (horner B H l).1=[]) :
    Five.val (val x H) l=0 :=
  representsZero (hornerOk h l).1 e

#print axioms vanished
end Sparse97
