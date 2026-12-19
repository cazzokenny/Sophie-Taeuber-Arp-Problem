import Plus.RectPair
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 900000
variable {q n : Nat} {a s : Rat} {ts : List Box} {e : Box} {skip : Bool}
theorem atLeastOne (h : e∈ts) (v : small q e.w s) :
    1≤count q e.l s ts := by
  have m : e∈kept q e.l s ts :=
    keep.mpr ⟨h,inside.center _ _ _,v⟩
  exact List.length_pos_of_mem m

theorem Square.test (sq : Square n ts) (p : IsPrime q) (neq : skip=true → separate ts)
    (h : e∈ts) : rules q 0 e.l e.w ts skip := by
  intro s _ fit out
  obtain ⟨c,hc,atBoundary⟩ := coveringLevel q e.l s out
  refine ⟨by have := atLeastOne h fit;omega,?_,c,hc,?_⟩
  · intro k;rw [Nat.zero_add];exact omitTwo p sq out (neq k)
  · have zero (x : Rat) (v : x=0 ∨ x=1) : window q e.l s c x=0 := by
      unfold window
      split
      · rename_i l;rw [atBoundary x l v];grind
      · rfl
    rw [sq.flux,zero 1 (.inr rfl),zero 0 (.inl rfl)];grind

theorem Square.side (sq : Square n ts) (p : IsPrime q) (neq : skip=true → separate ts)
    (h : e∈ts) : small q (↑(product skip 1 (n-1))) e.w := by
  have z := Box.nz (sq.correct e h)
  have t := small.refl q z
  exact compression p sq.correct (sq.test p neq h)
    (by have := sq.lower;have := sq.size;omega)
    (by have := atLeastOne h t;omega) z t

def allowance (skip : Bool) (n : Nat) := if skip=true then fact n/2 else fact n

theorem common (big : 3≤n) (skip : Bool) :
    allowance skip n=n*product skip 1 (n-1) := by
  have f : n*product false 1 (n-1)=fact n := by
    have p := productFact 0 (n-1)
    rw [Nat.zero_add,fact,Nat.mul_one] at p
    rw [p]
    have t : fact n=n*fact (n-1) := by cases n with
      | zero => omega
      | succ k => rfl
    simpa using t.symm
  cases skip with
  | false => exact f.symm
  | true =>
    change fact n/2=_
    apply Nat.div_eq_of_eq_mul_left (by decide)
    have a (l i : Nat) (b : 3≤l) : product false l i=product true l i := by
      induction i generalizing l with
      | zero => rfl
      | succ i ih =>
        rw [product,product,ih _ (by omega)]
        simp [price,show l≠2 by omega]
    rw [←f,show n-1=n-3+1+1 by omega]
    simp only [product,price,Bool.false_eq_true,false_and,if_false,if_true,true_and,
      show 1+1=2 by decide,show 2+1=3 by decide,show (1:Nat)≠2 by decide,
      a 3 (n-3) (by decide)]
    grind

theorem Square.localDen (sq : Square n ts) (p : IsPrime q) (neq : skip=true → separate ts)
    (h : e∈ts) : O q (↑(allowance skip n)*e.h) := by
  have t := sq.side p neq h
  apply O.change t
  rw [common sq.lower,Rat.natCast_mul]
  have z := sq.unit e h
  have b := Rat.mul_inv_cancel _ (Box.nz (sq.correct e h))
  calc
    _ = (product skip 1 (n-1):Rat)*e.w⁻¹*((n:Rat)*e.w*e.h) := by rw [z];grind
    _ = (n:Rat)*↑(product skip 1 (n-1))*e.h*(e.w*e.w⁻¹) := by grind
    _ = _ := by rw [b];grind
#print axioms Square.localDen
end Rect
