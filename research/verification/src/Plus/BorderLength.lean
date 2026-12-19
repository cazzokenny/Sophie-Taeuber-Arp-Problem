import Plus.BorderTheorem
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


/-- The sum of the two bounding spans has a telescoping formula
along the chain. The y-levels increase and each internal clip is
seen from both sides. -/
def spanSum (q : Box) := q.b-q.a+(q.f-q.e)
theorem spanEq (q : Box) : spanSum q=q.d-q.c+bot q+tip q := by
  unfold spanSum bot tip;omega

theorem totalSpan (z : Chain u a b ds) (v : ∀ q∈ds,q.d≤s)
    (i : u≤s) (j : b-a≤k) : agg spanSum ds≤s-u+2*k*ds.length := by
  induction z with
  | stop => simp [agg];omega
  | @link u a b q ds c l r w _ _ ih =>
    rw [List.forall_mem_cons] at v
    have h : tip q≤k := by unfold bot at w;omega
    have g := ih v.2 v.1 (by unfold tip at h;omega)
    rw [agg,spanEq,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
    unfold bot at w ⊢;omega

theorem leastSpan (n : ds≠[]) : ∃ q∈ds,spanSum q*ds.length≤agg spanSum ds := by
  have aux : ∃ q∈ds,∀ d∈ds,spanSum q≤spanSum d := by
    induction ds with
    | nil => contradiction
    | cons q ds ih =>
      by_cases h : ds=[]
      · subst ds;exact ⟨q,by simp,by simp⟩
      obtain ⟨d,k,l⟩ := ih h
      by_cases a : spanSum q≤spanSum d
      · exact ⟨q,by simp,List.forall_mem_cons.mpr ⟨Int.le_refl _,fun e j => Int.le_trans a (l _ j)⟩⟩
      exact ⟨d,List.mem_cons_of_mem _ k,List.forall_mem_cons.mpr ⟨by omega,l⟩⟩
  obtain ⟨q,m,e⟩ := aux
  have h := (leAgg (F:=fun _ => spanSum q) e).1
  have f (xs : List Box) : agg (fun _ => spanSum q) xs=spanSum q*xs.length := by
    induction xs with
    | nil => simp [agg]
    | cons d l ih => rw [agg,ih,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one];omega
  rw [f] at h;exact ⟨q,m,h⟩

theorem sq (x : Int) : 0≤x^2 := by
  rw [show (2:Nat)=1+1 by rfl,Int.pow_succ,Int.pow_one]
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  rw [←Int.neg_mul_neg];apply Int.mul_nonneg <;> omega

variable (H : Setup p m s k t ps)
include H

theorem spanBound (n : q∈ps) : 12*s^2≤(p:Int)*(spanSum q)^2 := by
  have h : 2*q.area≤(spanSum q)^2 := by
    rw [clipArea,spanSum]
    have := sq (q.b-q.a-(q.f-q.e))
    have := sq (bot q);have := sq (tip q);grind
  have g := Int.mul_le_mul_of_nonneg_left h (show 0≤(p:Int) by omega)
  rw [show (p:Int)*(2*q.area)=2*((p:Int)*q.area) by grind,area H n] at g
  omega

theorem chainBound :
    let r : Int := (exceptions ps).length
    3*s^2*r^2≤(p:Int)*(s+r*k)^2 := by
  obtain ⟨l,f,z⟩ := chain H
  have i := H.grid.side;have a := short H
  have v : ∀ q∈l,q∈ps := fun d n => (linkProps H (f.mem_iff.mpr n)).1
  have u := totalSpan (s:=s) (k:=k) z (fun q n => (bounds H (v q n)).2.2.2.1)
    (by omega) (by omega)
  have n : l≠[] := fun h => by have := (emptiness z).mp h;omega
  obtain ⟨q,m,h⟩ := leastSpan n
  have w := spanBound H (v q m)
  have b := ok H (v q m);unfold Box.ok at b
  have pos : 0≤spanSum q*l.length :=
    Int.mul_nonneg (by unfold spanSum;omega) (by omega)
  have step : spanSum q*l.length≤2*(s+l.length*k) := by grind
  have g := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul step step pos (by omega))
    (show 0≤(p:Int) by omega)
  have d := Int.mul_le_mul_of_nonneg_right w (sq l.length)
  dsimp only;rw [f.length_eq]
  grind

end Border19
