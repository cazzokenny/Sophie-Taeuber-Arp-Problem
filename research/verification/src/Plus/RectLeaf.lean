import Plus.RectNotch
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 900000
variable {q n : Nat} {x y s a : Rat} {ts : List Box} {e d : Box}
theorem excludes (out : ¬O q s⁻¹) (h : inside q a s 0) (k : inside q a s 1) : False :=
  out (O.change (k.diff h) (by grind))

theorem strictRatio (p : IsPrime q) (b : ¬small q y x) (xn : x≠0) (yn : y≠0) :
    O q ((x*y⁻¹)/q) := by
  apply Thin.reciprocal p
  intro u
  apply b
  apply u.change
  have a : (x*y⁻¹)*(y*x⁻¹)=1 := by
    calc
      _ = (x*x⁻¹)*(y*y⁻¹) := by grind
      _ = _ := by rw [Rat.mul_inv_cancel _ xn,Rat.mul_inv_cancel _ yn];grind
  have nz : x*y⁻¹≠0 := by intro e;rw [e] at a;grind
  calc
    _ = (x*y⁻¹)⁻¹*((x*y⁻¹)*(y*x⁻¹)) := by rw [a];grind
    _ = ((x*y⁻¹)⁻¹*(x*y⁻¹))*(y*x⁻¹) := by grind
    _ = _ := by rw [Rat.inv_mul_cancel _ nz];grind

theorem outsideCost (p : IsPrime q) (w : e.ok) (he : full q a s e) (hx : inside q a s x)
    (u : d.ok) (h : ¬full q a s d) :
    O q ((e.w/q)*cost (spike x) d) := by
  by_cases y : d.l=x ∨ d.r=x
  · have c : crosses q a s d := ⟨by grind,h⟩
    have b : ¬small q d.w e.w := fun f => crossing c (f.trans (he.2.diff he.1) (Box.nz w))
    have r := strictRatio p b (Box.nz w) (Box.nz u)
    rw [Rat.div_def] at r ⊢
    unfold cost spike
    have t (a : Rat) : O q (if a=x then 1 else 0) := by
      split
      · exact one _
      · exact O.zero _
    exact (r.mul ((t d.r).sub (t d.l))).change (by grind)
  · apply (O.zero q).change;unfold cost spike;grind

theorem outsideSum (p : IsPrime q) (v : valid ts) (w : e.ok) (he : full q a s e)
    (hx : inside q a s x) :
    O q ((e.w/q)*(total ts (cost (spike x))-total (kept q a s ts) (cost (spike x)))) := by
  classical
  induction ts with
  | nil => exact (O.zero _).change (by simp only [kept,List.filter_nil,nil];grind)
  | cons d ds ih =>
    have u := ih (fun t m => v t (by simp [m]))
    have d0 := v d (by simp)
    simp only [kept,List.filter_cons,decide_eq_true_eq] at u ⊢
    rw [cons]
    split
    · rw [cons];exact u.change (by grind)
    · rename_i h
      exact ((outsideCost p w he hx d0 h).add u).change (by grind)

theorem noLeaf (p : IsPrime q) (sq : Square n ts) (lx : x≠0) (rx : x≠1)
    (h : kept q a s ts=[e,d] ∨ kept q a s ts=[d,e])
    (ex : x=e.l ∨ x=e.r) (dl : x≠d.l) (dr : x≠d.r) : False := by
  have u := keep.mp (show e∈kept q a s ts by rcases h with h|h <;> simp [h])
  have w := sq.correct e u.1
  have hx : inside q a s x := by rcases ex with rfl|rfl;exact u.2.1;exact u.2.2
  have g := outsideSum p sq.correct w u.2 hx
  rw [sq.flux] at g
  have z : cost (spike x) d=0 := by unfold cost spike;grind
  have b : total (kept q a s ts) (cost (spike x))=cost (spike x) e := by
    rcases h with h|h <;> rw [h,cons,cons,nil,z] <;> grind
  rw [b,show spike x 1=0 by unfold spike;grind,show spike x 0=0 by unfold spike;grind] at g
  apply Thin.separate p
  have nz := Rat.mul_inv_cancel _ (Box.nz w)
  have ne : e.l≠e.r := by unfold Box.ok at w;grind
  rw [Rat.div_def] at g
  unfold Thin.ball
  rw [Rat.div_def]
  rcases ex with h|h
  · apply g.change
    unfold cost spike
    rw [if_neg (by grind),if_pos (by grind)]
    calc
      _ = e.w*e.w⁻¹*(q:Rat)⁻¹ := by grind
      _ = _ := by rw [nz];grind
  · apply g.neg.change
    unfold cost spike
    rw [if_pos (by grind),if_neg (by grind)]
    calc
      _ = e.w*e.w⁻¹*(q:Rat)⁻¹ := by grind
      _ = _ := by rw [nz];grind
#print axioms noLeaf
end Rect
