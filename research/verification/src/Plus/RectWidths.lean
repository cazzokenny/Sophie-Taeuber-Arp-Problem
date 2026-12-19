import Plus.RectArrays
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 910000
variable {u v : Rat} {k t : Nat} {e : Box} {ts : List Box}
theorem noOverlap (h : Notch 139 3 u v ts) (l : exactLevel u 134)
    (b : t≤134) (he : e∈ts) (a : level e.w t)
    (f : full 2 0 (v*power (135-t)) e.flip) : False := by
  have d := (axes h l).2
  have vn := d.right
  have g : small 2 e.h (v*power (135-t)) := f.2.diff f.1
  have j := small.times a g (pnz _) (nonzero vn (pnz _))
  have k : power t*(v*power (135-t))=v*power 134*2 := by
    have z : power t*power (135-t)=power 134*2 := by
      unfold power;rw [←Rat.natCast_mul,←Nat.pow_add,show t+(135-t)=135 by omega,
        show 135=134+1 by decide,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
    rw [show power t*(v*power (135-t))=v*(power t*power (135-t)) by grind,z];grind
  change small 2 (e.w*e.h) (power t*(v*power (135-t))) at j
  rw [k] at j
  have m := d.rev.times (small.refl 2 (by decide : (2:Rat)≠0)) (by decide) (by decide)
  rw [Rat.one_mul] at m
  have z := j.trans m (nonzero (nonzero vn (pnz 134)) (by decide))
  have cl := O.mul (O.natural 2 139) z
  have r := h.unit _ he
  apply Thin.separate twoPrime
  apply cl.change
  rw [Rat.div_def,←Rat.mul_assoc,←Rat.mul_assoc,r];grind

open Classical in
noncomputable def tally (xs : List Box) (P : Box → Prop) :=
  (xs.filter (fun e => decide (P e))).length
theorem leTally {P Q : Box → Prop}
    (xs : List Box) (g : ∀ e∈xs, P e → ¬Q e) : tally xs P+tally xs Q≤xs.length := by
  classical
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    have a := g e (by simp)
    have u := ih (fun d w => g d (by simp [w]))
    simp only [tally,List.filter_cons,decide_eq_true_eq,List.length_cons] at u ⊢
    split <;> split <;> try simp only [List.length_cons]
    all_goals grind

theorem lowerTally (xs : List Box) (P Q : Box → Prop) (g : ∀ e∈xs, P e → Q e) :
    tally xs P ≤ tally xs Q := by
  classical
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    have a := g e (by simp)
    have u := ih (fun d w => g d (by simp [w]))
    simp only [tally,List.filter_cons,decide_eq_true_eq] at u ⊢
    split <;> split <;> try simp only [List.length_cons]
    all_goals grind

theorem projected (xs : List Box) (s : Rat) :
    tally xs (fun e => full 2 0 s e.flip)=count 2 0 s (xs.map Box.flip) := by
  simp [tally,count,kept,List.filter_map,Function.comp_def]

theorem distribution (h : Notch 139 3 u v ts) (l : exactLevel u 134) (a : 1≤t) (b : t≤134) :
    tally ts (fun e => level e.w t)=mark t-3 := by
  obtain ⟨c,d,i,j⟩ := paired h l a b
  rw [← projected] at d
  change tally ts (full 2 0 (power t))=_ at c
  have r := lowerTally ts (full 2 0 (power t)) (fun e => level e.w t)
    (fun _ _ he => he.2.diff he.1)
  have s := leTally (P:=fun e => level e.w t) (Q:=fun e => full 2 0 (v*power (135-t)) e.flip)
    ts (fun _ he => noOverlap h l b he)
  have z := h.size
  omega
#print axioms distribution
end Rect.Census
