import Plus.HermitianRigid
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {h k l : H K} {a b c d e f : K}

def delta (h k : H K) : H K := ⟨h.s-k.s,h.t-k.t,h.u-k.u,h.v-k.v⟩
def gap (h k : H K) := -(delta h k).det
def scale (g : K) (h : H K) : H K := ⟨g*h.s,g*h.t,g*h.u,g*h.v⟩
def adj (h : H K) : H K := ⟨h.t,h.s,-h.u,-h.v⟩
theorem adjRel (h : H K) : Rel h (adj h) := ((Cong.st h).rel).trans (negate _)

theorem gapIdentity (h k : H K) :
    gap h k*(h.s*k.s)=(h.s*k.u-k.s*h.u)^2+(h.s*k.v-k.s*h.v)^2+
    (h.s-k.s)*(h.s*k.det-k.s*h.det) := by
  simp only [gap,delta,H.det];grind
theorem sqPos {x : K} (n : x≠0) : 0<x^2 := by
  by_cases a : 0<x
  · have := OrderedRing.mul_lt_mul_of_pos_left a a;grind
  have b : 0< -x := by grind
  have := OrderedRing.mul_lt_mul_of_pos_left b b;grind
theorem cancel {x y z : K} (a : x≠0) (b : x*y=x*z) : y=z := by
  have := Field.of_mul_eq_zero (show x*(y-z)=0 by grind);grind

theorem positiveGap (r : h.Pos) (s : k.Pos) (a : h.det=k.det) (n : h≠k) : 0<gap h k := by
  have id := gapIdentity h k
  rw [←a] at id
  have u := OrderedRing.sq_nonneg (a:=h.s*k.u-k.s*h.u)
  have v := OrderedRing.sq_nonneg (a:=h.s*k.v-k.s*h.v)
  have j := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.sq_nonneg (a:=h.s-k.s)) (Std.le_of_lt r.2)
  by_cases p : 0<gap h k
  · exact p
  have g := OrderedRing.mul_le_mul_of_nonneg_right (show gap h k≤0 by grind)
    (Std.le_of_lt (show 0<h.s*k.s by have := OrderedRing.mul_lt_mul_of_pos_left s.1 r.1;grind))
  have w : h.s=k.s := by
    by_cases e : h.s=k.s
    · exact e
    have := OrderedRing.mul_lt_mul_of_pos_right (sqPos (show h.s-k.s≠0 by grind)) r.2;grind
  have f (x : K) (i : x^2≤0) : x=0 := by
    by_cases b : x=0
    · exact b
    have := sqPos b;grind
  have d := f (h.s*k.u-k.s*h.u) (by grind)
  have e := f (h.s*k.v-k.s*h.v) (by grind)
  rw [←w] at d e
  have q : h.s≠0 := by have := r.1;grind
  have x := cancel q (show h.s*k.u=h.s*h.u by grind)
  have y := cancel q (show h.s*k.v=h.s*h.v by grind)
  unfold H.det at a;rw [←w,x,y] at a
  have t := cancel q (show h.s*k.t=h.s*h.t by grind)
  cases h;cases k;simp only [ne_eq,H.mk.injEq] at n;grind

theorem congruenceIdentity (h k : H K) (z : Col K) :
    (adj h).Q (T (delta h k) z)=gap h k*k.Q z+(h.det-k.det)*(delta h k).Q z := by
  simp only [adj,T,H.Q,H.det,N,gap,delta];grind

theorem scaleGap {w : H K} {g : K} (a : delta h k=scale g w) : gap h k=g^2*(-w.det) := by
  rw [gap,a];simp only [H.det,scale];grind
theorem gapOne {w : H K} {g : K} (p : g≠0) (t : h.det=k.det) (a : delta h k=scale g w)
    (i : zi w.s) (j : zi w.t) (m : zi w.u) (n : zi w.v) (z : -w.det=1) : Rel h k := by
  apply (adjRel h).trans
  left
  let x := Col.mk w.s 0 w.u (-w.v)
  let y := Col.mk w.u w.v w.t 0
  refine ⟨x,y,⟨i,z0,m,n.neg⟩,⟨m,n,j,z0⟩,?_,?_⟩
  · have q : D x y=w.det^2 := by simp only [D,N,x,y,H.det];grind
    rw [q,show w.det= -1 by grind];grind
  intro u
  have q : mix x y u=T w u := by simp only [mix,T,x,y,Col.mk.injEq];grind
  rw [q]
  have b := congruenceIdentity h k u
  rw [scaleGap a,z,t,a] at b
  have r : (adj h).Q (T (scale g w) u)=g^2*(adj h).Q (T w u) := by
    simp only [T,scale,H.Q,N];grind
  rw [r] at b
  apply cancel (show g^2≠0 by have := sqPos p;grind)
  grind
end Shape24
