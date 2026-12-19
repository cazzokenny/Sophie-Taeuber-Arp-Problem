import Std
/-! The rational strip recurrence for Study 03. Index zero denotes
the initial cut. The final index is retained even though it is unused. -/
open Std Lean.Grind
namespace Peel
set_option maxHeartbeats 1200000
theorem cast1 (i : Nat) : ((i+1:Nat):Rat) = (i:Rat)+1 := by simp [Rat.natCast_add]
theorem cast2 (i : Nat) : ((i+2:Nat):Rat) = (i:Rat)+2 := by simp [Rat.natCast_add]
theorem canc {a b x : Rat} (hx : 0<x) (e : a*x=b*x) : a=b := by
  have he := Rat.mul_inv_cancel x (by grind)
  calc
    _ = a*x*x⁻¹ := by rw [Rat.mul_assoc,he];grind
    _ = _ := by rw [e,Rat.mul_assoc,he];grind
theorem small {a b x : Rat} (hx : 0<x) (e : a*x<b*x) : a<b :=
  Rat.lt_of_mul_lt_mul_right e (by grind)

def seq (R x : Rat) : Nat → Rat
  | 0 => x
  | i+1 => (R-i-1) / seq R x i
theorem pos {R x : Rat} (hx : 0<x) (i : Nat) (hi : (i:Rat)<R) : 0<seq R x i := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [cast1] at hi
    rw [seq,Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (ih (by grind)))

theorem prod {R x : Rat} (hx : 0<x) (i : Nat) (hi : (i:Rat)+1<R) :
    seq R x (i+1)*seq R x i = R-i-1 := by
  have l := pos hx i (R:=R) (by grind)
  rw [seq,Rat.div_mul_cancel (by grind)]
theorem step {R x : Rat} (hx : 0<x) (i : Nat) (hi : (i:Rat)+2<R) :
    seq R x (i+2)*(R-i-1) = seq R x i*(R-i-2) := by
  have l := prod hx i (R:=R) (by grind)
  have u := prod hx (i+1) (R:=R) (by rw [cast1];grind)
  rw [cast1] at u
  calc
    _ = seq R x (i+2)*(seq R x (i+1)*seq R x i) := by rw [l]
    _ = _ := by rw [←Rat.mul_assoc,u];grind

theorem decreasing {R x : Rat} (hx : 0<x) (i : Nat) (hi : (i:Rat)+2<R) :
    seq R x (i+2)<seq R x i := by
  have h := step hx i hi
  have l := pos hx i (R:=R) (by grind)
  apply small (show 0<R-i-1 by grind)
  grind

/-- The strict lower product estimate. The slack after clearing
denominators is exactly c/2. -/
theorem wallis (a b v c d : Rat) (hc : 0<c) (hv : 1<v) (e : b*v = a*(v-1))
    (base : c*(2*v+1)<d*a^2) : c*(2*v-3)<d*b^2 := by
  have p : 0<v := by grind
  have m := Rat.mul_pos (show 0<v-1 by grind) (show 0<v-1 by grind)
  have h := Rat.mul_lt_mul_of_pos_right base m
  have f := congrArg (fun x : Rat => x^2) e
  apply small (Rat.mul_pos p p)
  dsimp only at f
  have df := congrArg (fun z => d*z) f
  dsimp only at df
  grind

theorem bound {R x c d : Rat} (hx : 0<x) (hc : 0<c)
    (b0 : c*(2*R-1)<d*x^2) (b1 : c*(2*R-3)<d*(seq R x 1)^2)
    (i : Nat) (hi : (i:Rat)<R) :
    c*(2*(R-i)-1)<d*(seq R x i)^2 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => rw [seq];grind
    | 1 => grind
    | j+2 =>
      rw [cast2] at hi ⊢
      have h := ih j (by omega) (by grind)
      have e := step hx j hi
      have eq : seq R x (j+2)*(R-j-1) = seq R x j*(R-j-1-1) := by grind
      have b := wallis _ _ _ _ d hc (by grind) eq (by grind)
      grind

theorem last (x y : Rat) (a : 0<y) (e : y*5=x*3)
    (h : 25*6<54*x^2) : 1<y := by
  have hs := congrArg (fun z : Rat => z^2) e
  dsimp only at hs
  by_cases b : 1<y
  · exact b
  have l := Rat.mul_le_mul_of_nonneg_left (show y≤1 by grind) (show 0≤y by grind)
  have sq : 25*y^2=9*x^2 := by grind
  have z : y^2≤1 := by grind
  grind

theorem armBound {R x : Rat} (hx : 0<x) (big : 4<R)
    (b0 : 25*(2*R-1)<54*x^2) (b1 : 25*(2*R-3)<54*(seq R x 1)^2)
    (i : Nat) (hi : 2*(i:Rat)+5≤2*R ∨ 2*(i:Rat)+3=2*R) :
    1<seq R x i := by
  have b := bound hx (by grind : (0:Rat)<25) b0 b1
  have p := pos hx i (R:=R) (by grind)
  rcases hi with hi|hi
  · have v := b i (by grind)
    by_cases g : 1 < seq R x i
    · exact g
    have h := Rat.mul_le_mul_of_nonneg_left (show seq R x i≤1 by grind) (show 0≤seq R x i by grind)
    grind
  · match i with
    | 0 => grind
    | 1 => grind
    | i+2 =>
      rw [cast2] at hi
      have v := b i (by grind)
      have e := step hx i (R:=R) (by grind)
      have u := congrArg (fun z => z*seq R x (i+2)) hi
      have w := congrArg (fun z => z*seq R x i) hi
      dsimp only at u w
      exact last (seq R x i) _ p (by grind) (by grind)

theorem stepCmp {x y a b v u : Rat}
    (hy : 0<y) (h : y<x) (hv : 1<v) (hu : v≤u)
    (left : a*u=x*(u-1)) (right : b*v=y*(v-1)) : b<a := by
  have u0 : 0<u := by grind
  have v0 : 0<v := by grind
  have w := Rat.mul_pos (show 0<u-1 by grind) v0
  have e := Rat.mul_lt_mul_of_pos_right h w
  have l := Rat.mul_le_mul_of_nonneg_left hu (show 0≤y by grind)
  have ca := congrArg (fun z => z*v) left
  have cb := congrArg (fun z => z*u) right
  apply small (Rat.mul_pos u0 v0)
  dsimp only at ca cb
  grind

/-- Propagation along two interleaving progressions. -/
theorem interlace (R S x y : Rat) (i j : Nat)
    (hx : 0<x) (hy : 0<y) (h : seq S y j < seq R x i)
    (d : S-j≤R-i) (k : Nat) (hi : ((j+2*k:Nat):Rat) < S) :
    seq S y (j+2*k) < seq R x (i+2*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show j+2*(k+1)=j+2*k+2 by omega] at hi ⊢
    rw [show i+2*(k+1)=i+2*k+2 by omega]
    rw [cast2] at hi
    have l := ih (by grind)
    have t : S-(j+2*k:Nat) ≤ R-(i+2*k:Nat) := by rw [Rat.natCast_add,Rat.natCast_add];grind
    have a := step hx (i+2*k) (R:=R) (by grind)
    have b := step hy (j+2*k) hi
    rw [show R-(i+2*k:Nat)-2=R-(i+2*k:Nat)-1-1 by grind] at a
    rw [show S-(j+2*k:Nat)-2=S-(j+2*k:Nat)-1-1 by grind] at b
    exact stepCmp (pos hy _ (by grind)) l (by grind) (by grind) a b
#print axioms armBound
#print axioms interlace
end Peel
