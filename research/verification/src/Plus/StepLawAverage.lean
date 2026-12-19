import Plus.StepLawSums
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1500000
variable {q : Nat} {a b : Int}

theorem inReps (h : IsPrime q) (x : Int) : x%(q:Int)∈reps q := by
  have := h.1
  exact repsMem.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem wraps (q : Nat) (x : Int) : (q:Int)∣x%(q:Int)-x :=
  ⟨-(x/(q:Int)),by have := Int.emod_add_mul_ediv x (q:Int);grind⟩

theorem affineSum (h : IsPrime q) (u : ¬(q:Int)∣a) (b : Int) (f : Int → Int)
    (c : ∀ x y,(q:Int)∣x-y → f x=f y) : sigma q (fun x => f (a*x+b))=sigma q f := by
  have g := rearrange q (fun x => (a*x+b)%(q:Int)) f (fun _ _ => inReps h _) (by
    intro x t y v e
    have w := Int.dvd_sub (wraps q (a*y+b)) (wraps q (a*x+b))
    dsimp only at e
    rw [e] at w
    exact repsEq t v (Zig.remove h u (Zig.viaD w (by grind))))
  exact (totals q _ _ (fun _ => (c _ _ (wraps q _)).symm)).trans g

theorem zeroMass (q : Nat) : sigma q (fun _ => 0)=0 := by
  unfold sigma total
  induction reps q <;> simp_all

theorem scales (q : Nat) (f : Int → Int) (a : Int) :
    sigma q (fun x => a*f x)=a*sigma q f := by
  simpa only [zeroMass,Int.zero_add] using linear q (fun _ => 0) f a

theorem nonsquare (h : IsPrime q) (l : 2<q) : ∃ a, ¬(q:Int)∣a ∧ chi q a= -1 := by
  apply Classical.byContradiction
  intro k
  have m := Monic.next (minusOne (show 0<q/2 by omega)) 0
  have d : (reps q).Pairwise (fun x y => ¬(q:Int)∣x-y) :=
    List.Pairwise.imp_of_mem (fun a b n e => n (repsEq a b e)) (uniqueReps q)
  have w := rootBound h m _ d (by
    intro x _
    rw [Int.add_zero]
    by_cases r : (q:Int)∣x
    · exact Int.dvd_mul_of_dvd_left r
    have eq := (chiUnit r).resolve_right (fun s => k ⟨x,r,s⟩)
    have t := chiPow h l x
    rw [eq] at t
    exact Int.dvd_mul_of_dvd_right t)
  rw [repsLength] at w
  omega

theorem chiSum (h : IsPrime q) (l : 2<q) : sigma q (chi q)=0 := by
  obtain ⟨a,u,v⟩ := nonsquare h l
  have k := affineSum h u 0 (chi q) (fun _ _ => chiCongr h l)
  simp only [Int.add_zero,chiMul h l,v,scales] at k
  omega

theorem translated (h : IsPrime q) (l : 2<q) (a : Int) :
    sigma q (fun x => chi q (x+a))=0 := by
  have v := affineSum h (a:=1) (smallUnit (by decide) (by omega)) a (chi q)
    (fun _ _ => chiCongr h l)
  simpa only [Int.one_mul,chiSum h l] using v
end Local05
