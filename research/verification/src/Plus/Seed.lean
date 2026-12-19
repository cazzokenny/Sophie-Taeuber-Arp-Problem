import Plus.Fractions
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
def data (b : Bool) := if b then heights else widths
def agree : List Rect → List Fr → Bool
  | [],[] => true
  | r::rs,f::fs => decide (0<r.u ∧ 0<f.2 ∧ r.u*f.2 = dimD*f.1) && agree rs fs
  | _,_ => false
theorem approved (b : Bool) : agree (board b) (data b) = true := by cases b <;> decide +kernel

variable {x : Rat} {q : Fr}
theorem trace (i : Reads q x) (rs : List Rect) (fs : List Fr) (h : agree rs fs=true) :
    Names (fs.map (Lengths.mul q)) (rs.map (length x)) := by
  induction rs generalizing fs with
  | nil =>
    cases fs
    · exact .nil
    · simp [agree] at h
  | cons r rs ih =>
    cases fs with
    | nil => simp [agree] at h
    | cons f fs =>
      simp only [agree,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨u,v,j⟩,l⟩ := h
      have z := congrArg (fun a : Int => (a:Rat)) j
      simp only [Rat.intCast_mul,Rat.intCast_natCast] at z
      have w : Reads f ((r.u:Rat)/dimD) := by
        refine ⟨?_,Rat.natCast_pos.mpr v,?_⟩
        · rw [Rat.div_def];exact Rat.mul_pos (castPos u) (Rat.inv_pos.mpr edim)
        · apply canc edim
          rw [Rat.mul_assoc,Rat.mul_comm (f.2:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (by have := edim;grind)]
          grind
      apply Names.cons _ (ih fs l)
      have a := i.mul w
      rw [show x*((r.u:Rat)/dimD)=length x r by unfold length;rw [Rat.div_def,Rat.div_def];grind] at a
      exact a
theorem seedNames (i : Reads q x) (extra flip : Bool) :
    Names ((if extra then widths++heights else data flip).map (Lengths.mul q)) (patch x extra flip) := by
  cases extra
  · exact trace i _ _ (approved flip)
  · simp only [if_true,List.map_append,patch]
    exact (trace i _ _ (approved false)).join (trace i _ _ (approved true))
#print axioms seedNames
end Exact
