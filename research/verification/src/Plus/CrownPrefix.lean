import Plus.CrownEarly
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}

inductive Steps : Nat → Int → Bool → Int → Int → Prop where
  | start {m f x} : Steps 0 m f x x
  | col {m x y w n} (l : 1<m) (h : 0<y) (e : y*m=x*(m-1)) (u : Steps n (m-1) false y w) :
      Steps (n+1) m true x w
  | row {m x w n} (l : 1<m) (u : Steps n (m-1) true x w) :
      Steps (n+1) m false x w

theorem update {n : Nat} {f : Bool} (e : Ratio R x a b)
    (u : Steps n m f x w) :
    Ratio R w (ratioAfter n m f a b).1 (ratioAfter n m f a b).2 := by
  induction u generalizing a b with
  | start => exact e
  | @col M X Y _ _ l _ h _ ih =>
    have t := shorten (m:=M-1) (y:=Y) e (by omega) (by rw [Int.sub_add_cancel];exact h)
    rw [Int.sub_add_cancel] at t
    exact ih t
  | row _ _ ih => exact ih e

theorem upper {n : Nat} {f : Bool} (u : Steps n m f x w) (s : 0<x) (l : x≤W) :
    0<w ∧ w≤W := by
  induction u with
  | start => exact ⟨s,l⟩
  | @col M X Y _ _ v t e _ ih =>
    have := Int.lt_of_mul_lt_mul_right (a:=M) (b:=Y) (c:=X) (by grind) (by omega)
    exact ih t (by omega)
  | row _ _ ih => exact ih s l

theorem smallProduct {n : Nat} {f : Bool} (h : m=k-1 ∨ m=k-2) (l : 3<k)
    (c : n≤2 ∨ n=3 ∧ f=false) :
    (ratioAfter n m f k 1).1≤k^2 := by
  have g := Int.mul_pos (show 0<k-1 by omega) (show 0<k by omega)
  rcases c with c|⟨rfl,rfl⟩
  · have d : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases d with rfl|rfl|rfl <;> cases f <;> rcases h with rfl|rfl <;> simp [ratioAfter] <;> grind
  rcases h with rfl|rfl <;> simp [ratioAfter] <;> grind

theorem bounds {d : Row} (h : d∈rows) :
    24<(prime:Int) ∧ d.k<prime ∧ 24*(d.k^2)^2<(prime:Int)^2 := by
  have v := (checkedRow h).2.1
  have s := (checkedRow h).1
  have w := Int.mul_pos (show 0<d.k by omega) (show 0<d.k-1 by omega)
  have z := Int.mul_lt_mul_of_pos_right v (show 0<d.k^2 from Int.pow_pos (by omega))
  have t := Int.mul_lt_mul_of_pos_left (show d.k^2<(prime:Int) by omega)
    (show (0:Int)<prime by decide)
  exact ⟨by decide,by grind,by grind⟩
end Count15
