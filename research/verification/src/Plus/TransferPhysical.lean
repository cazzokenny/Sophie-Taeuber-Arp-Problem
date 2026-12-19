import Plus.TransferThreshold
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


/-- Unnormalised equal-area square. Distinctness is up to interchange of
the two axes. Integer Mondrian squares are a special case. -/
structure Mondrian (n : Nat) (w : Rat) (xs : List Box) : Prop where
  lower : 2≤n
  side : 0<w
  size : xs.length=n
  fit : ∀ e∈xs,Split20.inside w w e
  area : ∀ e∈xs,(n:Rat)*e.w*e.h=w*w
  pack : ∀ x y,total xs (weight (step x) (step y))=(step x w-step x 0)*(step y w-step y 0)
  distinct : xs.Pairwise Split20.unequal

theorem normStep (p : 0<w) (x : Rat) :
    (fun y => step x (w⁻¹*y))=step (w*x) := by
  funext y
  have t := Rat.inv_pos.mpr p
  have n := Rat.mul_inv_cancel w (by grind)
  have g : w⁻¹*y≤x ↔ y≤w*x := by
    constructor
    · intro h
      have i := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt p)
      rw [←Rat.mul_assoc,n,Rat.one_mul] at i;exact i
    intro h
    have i := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt t)
    rw [←Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind),Rat.one_mul] at i;exact i
  simp only [step,g]

theorem Mondrian.normalize (M : Mondrian n w xs) :
    Template n (xs.map (scale w⁻¹ w⁻¹)) := by
  have p := M.side;have i := Rat.inv_pos.mpr p
  have b := Rat.inv_mul_cancel w (by grind)
  have r := Rat.mul_inv_cancel w (by grind)
  have u := Rat.natCast_pos.mpr (show 0<n by have := M.lower;omega)
  refine ⟨M.lower,by rw [List.length_map,M.size],?_,?_,?_,scaleDiff ?_ i _⟩
  · intro e v
    obtain ⟨q,j,rfl⟩ := List.mem_map.mp v
    obtain ⟨l₁,l₂,l₃,h₁,h₂,h₃⟩ := M.fit q j
    have h (x y : Rat) (a : 0≤x) (d : x<y) (f : y≤w) :
        0≤w⁻¹*x ∧ w⁻¹*x<w⁻¹*y ∧ w⁻¹*y≤1 :=
      ⟨Rat.mul_nonneg (Rat.le_of_lt i) a,Rat.mul_lt_mul_of_pos_left d i,by
        have := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt i);grind⟩
    have := h _ _ l₁ l₂ l₃;have := h _ _ h₁ h₂ h₃
    simp only [Box.ok,scale];grind
  · intro e v
    obtain ⟨q,j,rfl⟩ := List.mem_map.mp v
    rw [(widths _ _ _).1,(widths _ _ _).2]
    calc
      _ = ((n:Rat)*q.w*q.h)*w⁻¹*w⁻¹ := by grind
      _ = _ := by rw [M.area _ j,Rat.mul_assoc w w _,r];grind
  · apply integration;intro x y
    rw [mass,scaleTotal,normStep p,normStep p,M.pack]
    have a (t : Rat) : step (w*t) w=step t 1 ∧ step (w*t) 0=step t 0 := by
      have l := congrFun (normStep p t) w
      have g := congrFun (normStep p t) 0
      simp only [b,Rat.mul_zero] at l g;exact ⟨l.symm,g.symm⟩
    rw [(a x).1,(a x).2,(a y).1,(a y).2];grind
  apply List.Pairwise.imp_of_mem _ M.distinct
  intro e v j k z f
  have a := M.area e j;have t := M.area v k
  have q : 0<e.w := by have := M.fit e j;unfold Split20.inside at this;unfold Box.w;grind
  apply z;left;refine ⟨f,?_⟩
  apply Peel.canc (Rat.mul_pos u q);rw [←f] at t;grind

theorem mondrian (M : Mondrian n w xs) (b : n≤39996585628697) :
    Border19.PairPerfect 119989756886297 39996585628765 :=
  Pinned19.criterionP.2.mpr
    (transfer ⟨primeL,by decide⟩ M.normalize b (by decide) (by decide))

end Transfer19
