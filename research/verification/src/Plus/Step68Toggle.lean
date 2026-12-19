import Plus.Step68Bands
import Plus.Step68Cuts
namespace Band68
open Cut68
set_option maxHeartbeats 1400000
def on (x : Point) : List Rat → Prop
  | [] => False
  | a::l => (x.lower a ∧ ¬on x l) ∨ (¬x.lower a ∧ on x l)
def filled (x : Point) : List Rat → Prop
  | [] => False
  | [_] => False
  | a::b::l => x.inSeg a b ∨ filled x l

variable {x : Point} {l : List Rat}
theorem before (p : ∀ a∈l, ¬x.lower a) : ¬on x l := by
  induction l with
  | nil => simp [on]
  | cons a l ih =>
    rw [List.forall_mem_cons] at p
    rw [on];have := ih p.2;grind

theorem after (p : ∀ a∈l, x.lower a) : on x l ↔ l.length%2=1 := by
  induction l with
  | nil => simp [on]
  | cons a l ih =>
    rw [List.forall_mem_cons] at p
    rw [on,ih p.2,List.length_cons]
    simp only [p.1,true_and,not_true,false_and,or_false];omega

theorem alternating {x : Point} {l : List Rat} (e : l.length%2=0) (h : l.Pairwise (· < ·))
    (p : ∀ a∈l, ¬(x.lower a ∧ x.upper a)) : on x l ↔ filled x l := by
  match l with
  | [] => simp [on,filled]
  | [_] => simp at e
  | a::b::l =>
    rw [List.length_cons,List.length_cons] at e
    rw [List.pairwise_cons,List.pairwise_cons] at h
    rw [List.forall_mem_cons,List.forall_mem_cons] at p
    have ab := h.1 b List.mem_cons_self
    have z := alternating (x:=x) (l:=l) (by omega) h.2.2 p.2.2
    rw [on,on,filled,Point.inSeg,←z]
    by_cases r : x.lower b
    · have := x.down _ _ (by grind : a≤b) r
      grind
    have v := (x.total b).resolve_left r
    have k := before (l:=l) (x:=x) (by
      intro c s t
      have bc := h.2.1 c s
      exact r (x.down _ _ (by grind) t))
    grind

theorem boundedBands {right : Point} (h : l.Pairwise (· < ·))
    (r : ∀ a∈l, right.lower a) (endOff : ¬on right l)
    (p : ∀ a∈l, ¬(x.lower a ∧ x.upper a)) : l.length%2=0 ∧ (on x l ↔ filled x l) := by
  have t : l.length%2≠1 := fun e => endOff ((after r).mpr e)
  exact ⟨by omega,alternating (by omega) h p⟩
end Band68
