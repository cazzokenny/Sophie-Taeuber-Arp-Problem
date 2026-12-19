import Plus.TransferCharge
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


theorem atLimit (hp : Large p) (u : Square p xs) (n : e∈xs) :
    O p (p*e.h) ∧ O p e.w⁻¹ := by
  have z := u.localDen (skip:=false) hp.prime (by simp) n
  have a := u.lower
  change O p ((fact p:Rat)*e.h) at z
  have d : fact p=p*fact (p-1) := by cases p with
    | zero => omega
    | succ k => rfl
  rw [d,Rat.natCast_mul] at z
  have i := (factorialUnit hp.prime (show p-1<p by omega)).mul z
  have w : O p (p*e.h) := by
    apply i.change
    rw [show (fact (p-1):Rat)⁻¹*(p*fact (p-1)*e.h)=
      (fact (p-1):Rat)*(fact (p-1):Rat)⁻¹*(p*e.h) by grind,
      Rat.mul_inv_cancel _ (factnz _)];grind
  refine ⟨w,w.change ?_⟩
  have := u.unit e n;have := Rat.mul_inv_cancel e.w (Box.nz (u.correct e n))
  calc
    _ = (p:Rat)*e.h*(e.w*e.w⁻¹) := by grind
    _ = _ := by rw [show (p:Rat)*e.h*(e.w*e.w⁻¹)=((p:Rat)*e.w*e.h)*e.w⁻¹ by grind,
         u.unit e n];grind

def Regular (p : Nat) (x : Rat) := O p x ∧ O p x⁻¹

theorem cancelLocal (h : O p (x*y)) (l : x≠0) (r : O p x⁻¹) : O p y := by
  apply (r.mul h).change
  rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ l,Rat.one_mul]

theorem endpoint (hp : Large p) (u : Square p xs) (r : tiny p x)
    (b : Regular p y) (yv : 0<y) (i : e∈xs) (k : v∈xs) : x*e.w≠y*v.w := by
  intro g
  have o : O p (x*e.w) := by
    obtain ⟨t,j,h⟩ := r
    have z : O p ((p:Rat)*e.w) := (atLimit hp u.flip (List.mem_map_of_mem i)).1
    exact (j.mul z).change (by grind)
  have m := cancelLocal (o.change g) (by grind) b.2
  have f := uniform hp u k m e i
  have s := r.mul f
  have j := (s.change g).mul (atLimit hp u k).2
  have c : tiny p y := j.change (by rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Box.nz (u.correct _ k))];grind)
  exact Mate20.notTiny hp yv b.2 c

theorem before (hp : Large p) (u : Square n xs) (l : n<p)
    (r : tiny p x) (t : ¬O p y) (i : e∈xs) (k : v∈xs) : x*e.w≠y*v.w := by
  intro g
  have a : O p e.w := (u.flip.punit (List.mem_map_of_mem i) hp.prime l).1
  have w := (r.reg.mul a).change (g.trans (Rat.mul_comm _ _))
  exact t (cancelLocal w (Box.nz (u.correct _ k)) (u.punit k hp.prime l).2)

end Transfer19
