import Plus.RectExample
open Poly Contact Peel
namespace Rect
namespace Census
set_option maxHeartbeats 850000
variable {q k n i j : Nat} {a s t x y w : Rat} {ts : List Box}
/-- The next crossing radius pays for the discrepancy in the count,
with either sign of the boundary contribution. -/
theorem crossPay (p : IsPrime q) (v : valid ts) (nz : s≠0)
    (ne : 0<k)
    (out : let E := total ts (cost (window q 0 s 0))
           E-count q 0 s ts=(k:Rat) ∨ (count q 0 s ts:Rat)-E=k) :
    ∃ w : Rat, w≠0 ∧ small q s w ∧ count q 0 s ts<count q 0 w ts ∧
       small q ((k:Rat)*w) s := by
  have id := counted q 0 s ts
  have hc := inside.center q 0 s
  rcases nextEdge (a:=0) (s:=s) p v with z|⟨d,hd,cd,sm⟩
  · have f := sumEq ts (cost (window q 0 s 0)) (unit q 0 s)
      (fun e he => noJump (v _ he) (z _ he))
    have r := Rat.natCast_pos.mpr ne;grind
  obtain ⟨l,r⟩ := grows p v nz hd cd
  refine ⟨d.w,Box.nz (v _ hd),l,r,?_⟩
  let g := fun e => (d.w*s⁻¹)*(unit q 0 s e-cost (window q 0 s 0) e)
  have h : O q (total ts g) := by
    apply O.totalList
    intro e he
    by_cases b : crosses q 0 s e
    · have k := (delta hc e.r).sub (delta hc e.l)
      have w := sm _ he b
      apply (O.mul k w).neg.change
      unfold g cost unit
      rw [if_neg b.2];grind
    · apply (O.zero _).change
      unfold g
      rw [noJump (v _ he) b];grind
  unfold g at h
  rw [times,minus,id] at h
  rcases out with o|o
  · apply h.neg.change;rw [←o];grind
  · apply h.change;rw [←o];grind

theorem mono (q : Nat) (ts : List Box) (h : small q s t) (nz : s≠0) :
    count q 0 s ts≤count q 0 t ts := by
  classical
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have l (f : full q 0 s e) : full q 0 t e := ⟨f.1.expand h nz,f.2.expand h nz⟩
    simp only [count,kept,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> try simp only [List.length_cons]
    all_goals grind

def chain (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => f i*chain f (i+1) k
def rule (q : Nat) (ts : List Box) (f : Nat → Nat) (a t : Rat) (j : Nat) :=
  ∀ s, s≠0 → small q a s → ¬small q t s →
    count q 0 s ts<j ∧ ∃ w, w≠0 ∧ small q s w ∧ count q 0 s ts<count q 0 w ts ∧
      small q ((f (count q 0 s ts):Rat)*w) s

variable {f : Nat → Nat}
theorem next (g : rule q ts f a t j) (u : i+n=j) (l : i≤count q 0 s ts)
    (nz : s≠0) (fit : small q a s) :
    small q ((chain f i n:Rat)*t) s := by
  induction n generalizing s i with
  | zero =>
    unfold chain
    rw [show ((1:Nat):Rat)=1 by decide,Rat.one_mul]
    exact Classical.byContradiction fun h => by have := (g _ nz fit h).1;omega
  | succ n ih =>
    rw [chain,Rat.natCast_mul]
    by_cases z : small q t s
    · exact (O.mul (O.natural q (f i*chain f (i+1) n)) z).change
        (by rw [Rat.natCast_mul];grind)
    by_cases b : i<count q 0 s ts
    · have d := ih (i:=i+1) (s:=s) (by omega) (by omega) nz fit
      exact (O.mul (O.natural q (f i)) d).change (by grind)
    obtain ⟨_,w,wn,p,k,h⟩ := g s nz fit z
    have d := ih (i:=i+1) (s:=w) (by omega) (by omega) wn (fit.trans p nz)
    rw [show count q 0 s ts=i by omega] at h
    apply O.change (O.mul h d)
    calc
      _ = (↑(f i)*↑(chain f (i+1) n)*t*s⁻¹)*(w*w⁻¹) := by grind
      _ = _ := by rw [Rat.mul_inv_cancel _ wn];grind

theorem below (pr : IsPrime q) (xn : x≠0) (sn : s≠0) (g : ¬small q (x*(q:Rat)⁻¹) s) :
    small q s x := by
  by_cases b : small q s x
  · exact b
  have h := strictRatio pr b xn sn
  rw [Rat.div_def] at h
  exact False.elim (g (h.change (by grind)))
theorem chargeLow (pr : IsPrime q) (g : rule q ts f a t j)
    (xn : x≠0) (an : a≠0) (_fit : small q a x) (outside : ¬small q t x) :
    small q ((chain f 0 (count q 0 x ts+1):Rat)*(x*(q:Rat)⁻¹)) a := by
  have h : rule q ts f a (x*(q:Rat)⁻¹) (count q 0 x ts+1) := by
    intro s sn k d
    have v := below pr xn sn d
    exact ⟨Nat.lt_succ_of_le (mono _ _ v sn),(g _ sn k (fun l => outside (l.trans v sn))).2⟩
  exact next h (by omega) (by omega) an (small.refl _ an)
theorem chargeHigh (g : rule q ts f a t j) (xn : x≠0) (fit : small q a x)
    (out : ¬small q t x) :
    small q ((chain f (count q 0 x ts) (j-count q 0 x ts):Rat)*t) x :=
  next g (by have := (g x xn fit out).1;omega) (by omega) xn fit
#print axioms chargeHigh
end Census
end Rect
