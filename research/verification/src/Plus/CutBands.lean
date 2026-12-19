import Plus.PassResult
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


/-- Through widths L and R, in integer units. A short side adds or removes
only central slots, leaving at least L before and R after its interval. -/
structure Bands (p : Nat) (s k : Int) (ps : List Box) (C D : Box) (L R : Int)
    : Prop extends Data p s k ps C D where
  apart : C.d≠D.c
  left : 0≤L
  right : 0≤R
  widths : L+R≤s
  cLeft : L≤high ps s C.d C.a
  cRight : high ps s C.d C.a+k+R≤high ps s C.d s
  dLeft : L≤low ps s D.c (D.b-k)
  dRight : low ps s D.c (D.b-k)+k+R≤low ps s D.c s

def mid (s L R : Int) (F : Int → Int) (x : Int) :=
  L≤F x ∧ F x+R≤F s

def safe (ps : List Box) (s L R x z : Int) :=
  mid s L R (high ps s (z-x)) x

theorem gateMid (g : Gate s k a F G) (l : L≤F a) (r : F a+k+R≤F s)
    (u : -s≤x) (v : x≤s) : mid s L R F x ↔ mid s L R G x := by
  have o := g.left;have p := g.pos;have t := g.right
  have m := g.eq x u v
  have n := g.eq a o (by omega)
  have c := g.bounds
  unfold mid;unfold clip at m n
  by_cases i : x≤a
  · have := g.big.slope u i (by omega)
    omega
  have := g.small.slope o (show a≤x by omega) v
  by_cases j : a+k≤x
  · omega
  have := g.big.slope o (show a≤x by omega) v
  omega

variable (B : Bands p s k ps C D L R)
include B

theorem seam (a : -s≤x) (b : x≤s) (u : -s≤y) (v : y≤s) :
    mid s L R (high ps s y) x ↔ mid s L R (low ps s y) x := by
  have H := B.toData
  obtain ⟨i,j⟩ := thresholds H B.apart
  by_cases h : y=C.d
  · subst y;exact gateMid i B.cLeft B.cRight a b
  by_cases g : y=D.c
  · subst y;exact (gateMid j B.dLeft B.dRight a b).symm
  have f (n : Int) (w : -s≤n) : high ps s y n=low ps s y n := by
    have z := totalShift H w y
    have o := extremes H w
    have := B.g.side
    unfold high low;grind
  unfold mid
  have := B.g.side
  rw [f x a,f s (by omega)]

theorem linkV (a : -s≤x) (b : x≤s) (u : -s≤z-x) (v : z-x<s)
    (h : Q ps x z=0) : safe ps s L R x (z+1) ↔ safe ps s L R x z := by
  have := B.g.side
  have w := slide B.toData a b (z-x)
  rw [show x+(z-x)=z by omega,h] at w
  have c := slide B.toData (x:=s) (by omega) (by omega) (z-x)
  rw [gateZero B.toData (.inr rfl)] at c
  unfold safe;rw [show z+1-x=z-x+1 by omega,seam B a b (by omega) (by omega)]
  unfold low high;rw [if_neg (by omega),if_neg (by omega)]
  unfold mid;omega

theorem linkH (a : -s≤x) (b : x<s) (u : -s<z-x) (v : z-x≤s)
    (h : P ps x z=0) : safe ps s L R (x+1) z ↔ safe ps s L R x z := by
  have := B.g.side
  let y := z-(x+1)
  have e : y=z-(x+1) := rfl
  have w := slide B.toData a (by omega) y
  have d := stepP B.toData a y
  rw [show x+y+1=z by omega,h] at d
  have c := slide B.toData (x:=s) (by omega) (by omega) y
  rw [gateZero B.toData (.inr rfl)] at c
  unfold safe
  rw [show z-x=y+1 by omega,seam B a (by omega) (by omega) (by omega)]
  change mid s L R (high ps s y) _ ↔ _
  unfold low high;rw [if_neg (by omega),if_neg (by omega)]
  unfold mid;omega
end Cut20
