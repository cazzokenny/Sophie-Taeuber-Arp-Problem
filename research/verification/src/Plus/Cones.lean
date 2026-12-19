import Poly.Orientations
/-! Study 13. A fixed triangular tiling, its segment incidence map and
the orientation obstruction in signed-edge coordinates. -/
open Std Lean.Grind
namespace Orientation
namespace Four
abbrev face := List Nat
/-- Segments are 0..5. Regions in cyclic order are 6,7,8 and 9 in the centre. -/
def adjacent : List face := [[0,1,4,3],[1,2,5,4],[2,0,3,5],[3,4,5]]
def bounded : List face :=
  [[0,8,3,6],[1,6,4,7],[2,7,5,8],[4,6,3,9],[5,7,4,9],[3,8,5,9]]
def outer : face := [0,6,1,7,2,8]
def darts (f : face) : List (Nat × Nat) := f.zip (f.drop 1 ++ f.take 1)
def edgeList := adjacent.zipIdx.flatMap (fun (ns,i) => ns.map (fun j => (j,i+6)))
def allDarts := edgeList ++ edgeList.map Prod.swap
def recorded := (outer::bounded).flatMap darts
/-- Both directed sides of every incidence occur exactly once. -/
theorem mapCheck :
    edgeList.length=15 ∧ edgeList.Nodup ∧ allDarts.Nodup ∧
    recorded.Nodup ∧ recorded.length=30 ∧
    (∀ e ∈ allDarts, e ∈ recorded) ∧ (∀ e ∈ recorded, e ∈ allDarts) ∧
    bounded.length=6 ∧ (∀ f ∈ bounded, f.length=4 ∧ f.Nodup) ∧
    10 + (bounded.length+1) = edgeList.length+2 := by decide +kernel

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def frame (x y : K) := 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 15
def L0 (x y : K) := x+2*y-11
def L1 (x y : K) := 19-5*x-y
def L2 (x y : K) := 4*x-y+1
def C (x y : K) := 0 ≤ L0 x y ∧ 0 ≤ L1 x y ∧ 0 ≤ L2 x y
def A (x y : K) := 0 ≤ y ∧ x+y ≤ 15 ∧ 0 ≤ L0 x y ∧ L1 x y ≤ 0
def B (x y : K) := x+y ≤ 15 ∧ 0 ≤ x ∧ 0 ≤ L1 x y ∧ L2 x y ≤ 0
def D (x y : K) := 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ L2 x y ∧ L0 x y ≤ 0
theorem cover (x y : K) : frame x y ↔ A x y ∨ B x y ∨ D x y ∨ C x y := by
  unfold frame A B C D L0 L1 L2
  grind
/- All overlaps are on the specified lines. -/
omit [LawfulOrderLT K] [LT K] [OrderedRing K] in
theorem overlaps (x y : K) :
    (A x y → B x y → L1 x y=0) ∧ (B x y → D x y → L2 x y=0) ∧
    (D x y → A x y → L0 x y=0) ∧ (C x y → A x y → L1 x y=0) ∧
    (C x y → B x y → L2 x y=0) ∧ (C x y → D x y → L0 x y=0) := by
  unfold A B D C;grind

theorem segments (x y : K) :
    (A x y ∧ D x y ↔ L0 x y=0 ∧ 3≤x ∧ x≤11) ∧
    (A x y ∧ B x y ↔ L1 x y=0 ∧ 1≤x ∧ x≤2) ∧
    (B x y ∧ D x y ↔ L2 x y=0 ∧ 0≤x ∧ x≤1) ∧
    (C x y ∧ A x y ↔ L1 x y=0 ∧ 2≤x ∧ x≤3) ∧
    (C x y ∧ B x y ↔ L2 x y=0 ∧ 1≤x ∧ x≤2) ∧
    (C x y ∧ D x y ↔ L0 x y=0 ∧ 1≤x ∧ x≤3) := by
  unfold A B D C L0 L1 L2; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> grind

/-- In factor coordinates a positive cone contains the original ray
(a,b) and (x,y) precisely when every positive combination has positive area. -/
def together (a b x y : K) := ∀ s t : K, 0 ≤ s → 0 ≤ t → 0 < s+t →
  0 < (s*a+t*x)*(s*b+t*y)
theorem cone (a b x y : K) (ha : 0<a) (hb : 0<b) (hp : 0<x*y) :
    together a b x y ↔ 0 < x := by
  constructor
  · intro h
    by_cases k : 0 < x
    · exact k
    have g := h (-x) a (by grind) (by grind) (by grind)
    rw [show -x*a+a*x=0 by grind] at g
    grind
  · intro h s t hs ht hst
    have hy : 0 < y := by
      by_cases a' : 0 < y
      · exact a'
      have u := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ -y by grind)
      grind
    have addp (u v : K) (hu : 0 < u) (hv : 0 < v) : 0 < s*u+t*v := by
      by_cases k : 0 < s
      · have := OrderedRing.mul_pos k hu
        have l := OrderedRing.mul_nonneg ht (show 0 ≤ v by grind)
        grind
      · have := OrderedRing.mul_pos (show 0 < t by grind) hv
        have l := OrderedRing.mul_nonneg hs (show 0 ≤ u by grind)
        grind
    exact OrderedRing.mul_pos (addp a x ha h) (addp b y hb hy)

def label (a b x y : K) (w : Bool) := 0 < x*y ∧ (w=true ↔ together a b x y)
theorem readSign (a b x y : K) (ha : 0<a) (hb : 0<b) (w : Bool) (h : label a b x y w) :
    if w then 0<x else x<0 := by
  have hx : x≠0 := by intro hx;have v := h.left; rw [hx] at v;grind
  have hw := h.right.trans (cone a b x y ha hb h.1)
  split <;> grind

/-- Three points on oriented boundary lines. Their signed positions
are i, j and k from the start of each side. Interior intercepts may be arbitrary. -/
structure SignedFrame (K : Type) where
  H : K
  i : K
  j : K
  k : K
abbrev Labels := Bool × Bool × Bool × Bool
def signs (z : SignedFrame K) (w : Labels) :=
  let a := z.H-z.i
  let b := z.j
  let c := z.H-z.j
  let d := z.k
  let e := z.H-z.k
  let f := z.i
  label 24 48 (2*b-a) (5*a+2*b) w.1 ∧
  label 12 24 (d-2*c) (10*c+d) w.2.1 ∧
  label 12 21 (e+f) (2*f-e) w.2.2.1
def bad : List Labels :=
  [(false,true,true,false),(false,true,true,true),(true,false,false,false),(true,false,false,true)]
theorem labels : bad.length=4 ∧ bad.Nodup := by decide +kernel

theorem impossible (z : SignedFrame K) (w : Labels) (hw : w ∈ bad) : ¬ signs z w := by
  intro h
  have a := readSign _ _ _ _ (by exact (by grind : (0:K)<24)) (by grind) _ h.1
  have b := readSign _ _ _ _ (by exact (by grind : (0:K)<12)) (by grind) _ h.2.1
  have c := readSign _ _ _ _ (by exact (by grind : (0:K)<12)) (by grind) _ h.2.2
  have u := forbidden (z.H-z.i) z.j (z.H-z.j) z.k (z.H-z.k) z.i z.H (by grind) (by grind) (by grind)
  simp [bad] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> simp only [Bool.false_eq_true,if_true,if_false] at a b c <;> grind

#print axioms mapCheck
#print axioms cover
#print axioms segments
#print axioms impossible
end Four
end Orientation
