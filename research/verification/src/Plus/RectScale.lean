import Plus.RectSteps
open Contact Poly Peel 
namespace Rect
set_option maxHeartbeats 900000
/-- x is no larger than y in the q-adic absolute value, used for y ≠ 0. -/
def small (q : Nat) (x y : Rat) := O q (x*y⁻¹)
def inside (q : Nat) (a s t : Rat) := small q (t-a) s
def valid (ts : List Box) := ∀ e∈ts,e.ok
variable {q : Nat} {a b x y z s t u : Rat}
theorem one (q : Nat) : O q 1 := by simpa using O.natural q 1
theorem small.refl (q : Nat) (u : x≠0) : small q x x :=
  (one q).change (Rat.mul_inv_cancel _ u).symm
theorem small.zero (q : Nat) (y : Rat) : small q 0 y :=
  (O.zero q).change (by grind)
theorem small.add (h : small q x s) (u : small q y s) : small q (x+y) s :=
  (O.add h u).change (by grind)
theorem small.sub (h : small q x s) (u : small q y s) : small q (x-y) s :=
  (O.sub h u).change (by grind)
theorem small.trans (h : small q x y) (k : small q y z) (v : y≠0) :
    small q x z := by
  apply O.change (O.mul h k)
  calc
    _ = x*(y*y⁻¹)*z⁻¹ := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ v];grind
theorem small.swap (p : IsPrime q) (f : ¬small q x y) (u : x≠0) (v : y≠0) :
    small q y x := by
  apply O.cancel p f
  apply (one q).change
  calc
    1 = (x*x⁻¹)*(y*y⁻¹) := by rw [Rat.mul_inv_cancel _ u,Rat.mul_inv_cancel _ v];grind
    _ = _ := by grind

theorem Box.nz {p : Box} (h : p.ok) : p.w≠0 := by unfold Box.w;unfold Box.ok at h;grind
theorem Box.vertical {p : Box} (h : p.ok) : p.h≠0 := by unfold Box.h;unfold Box.ok at h;grind
theorem inside.center (q : Nat) (a s : Rat) : inside q a s a := by
  unfold inside;rw [show a-a=0 by grind];exact small.zero _ _
theorem inside.diff (l : inside q a s x) (r : inside q a s y) : small q (x-y) s := by
  rw [show x-y=(x-a)-(y-a) by grind];exact small.sub l r
theorem inside.go (h : inside q a s x) (v : small q (y-x) s) : inside q a s y := by
  unfold inside;rw [show y-a=y-x+(x-a) by grind];exact v.add h
theorem inside.back (h : inside q a s y) (v : small q (y-x) s) : inside q a s x := by
  unfold inside;rw [show x-a=(y-a)-(y-x) by grind];exact small.sub h v
theorem inside.expand (l : inside q a s x) (k : small q s t) (nz : s≠0) :
    inside q a t x := small.trans l k nz

def full (q : Nat) (a s : Rat) (e : Box) := inside q a s e.l ∧ inside q a s e.r
def crosses (q : Nat) (a s : Rat) (e : Box) := (inside q a s e.l ∨ inside q a s e.r) ∧ ¬full q a s e
open Classical in
noncomputable def kept (q : Nat) (a s : Rat) (ts : List Box) := ts.filter (fun e => decide (full q a s e))
noncomputable def count (q : Nat) (a s : Rat) (ts : List Box) : Nat := (kept q a s ts).length
theorem keep {ts : List Box} {e : Box} :
    e ∈ kept q a s ts ↔ e∈ts ∧ full q a s e := by simp [kept]

variable {ts : List Box}
theorem crossing {e : Box} (h : crosses q a s e) : ¬small q e.w s := by
  intro l
  rcases h with ⟨v|v,u⟩
  · exact u ⟨v,v.go l⟩
  · exact u ⟨v.back l,v⟩

theorem grows (p : IsPrime q) (validity : valid ts) (nz : s≠0)
    {e : Box} (eh : e∈ts) (j : crosses q a s e) :
    small q s e.w ∧ count q a s ts<count q a e.w ts := by
  classical
  have w := Box.nz (validity _ eh)
  have d := small.swap p (crossing j) w nz
  have mono (r : Box) (l : full q a s r) : full q a e.w r :=
    ⟨l.1.expand d nz,l.2.expand d nz⟩
  have new : full q a e.w e := by
    have f : small q (e.r-e.l) e.w := small.refl q w
    rcases j.1 with h|h
    · exact ⟨h.expand d nz,(h.expand d nz).go f⟩
    · exact ⟨(h.expand d nz).back f,h.expand d nz⟩
  have weak (xs : List Box) : count q a s xs ≤ count q a e.w xs := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons t xs ih =>
      simp only [count,kept,List.filter_cons,decide_eq_true_eq] at *
      have := mono t
      split <;> split <;> try simp only [List.length_cons]
      all_goals grind
  refine ⟨d,?_⟩
  clear validity
  induction ts with
  | nil => simp at eh
  | cons t xs ih =>
    have l := weak xs
    simp only [count,kept,List.filter_cons,decide_eq_true_eq] at ih l ⊢
    rcases List.mem_cons.mp eh with h|h
    · subst t;rw [if_pos new,if_neg j.2,List.length_cons];omega
    · have := ih h;have := mono t
      split <;> split <;> try simp only [List.length_cons]
      all_goals grind

end Rect
