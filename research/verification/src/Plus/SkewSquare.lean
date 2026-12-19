import Std
open Std Lean.Grind
namespace Frames39
set_option maxHeartbeats 1150000
structure Reading (K : Type) where
  w : K
  z : K
  r : K
  s : K
variable {K I : Type} [CommRing K]
def diag (x : Reading K) := x.w*x.z-x.r*x.r-x.s*x.s
def polar (x h : Reading K) := x.w*h.z+h.w*x.z-2*(x.r*h.r+x.s*h.s)
def add (x y : Reading K) : Reading K :=
  ⟨x.w+y.w,x.z+y.z,x.r+y.r,x.s+y.s⟩
def sub (x y : Reading K) : Reading K :=
  ⟨x.w-y.w,x.z-y.z,x.r-y.r,x.s-y.s⟩

/-- A common polynomial identity for conjugate solutions, linearization,
and same-sign secants. The three instances use 1, 0 and -1. -/
theorem squares (x h : Reading K) (c : K) :
    (diag x-c*diag h)*h.w^2+(h.w*x.r-x.w*h.r)^2+(h.w*x.s-x.w*h.s)^2+
    (x.w^2+c*h.w^2)*diag h=x.w*h.w*polar x h := by
  unfold diag polar;grind

def total (L : List I) (f : I → K) :=
  (L.map f).sum
theorem sumDiff (L : List I) (f g : I → K) :
    total L (fun i => f i-g i)=total L f-total L g := by
  induction L with
  | nil => simp [total];grind
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *;grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem control {x h : Reading K} {c : K} (q : 0<diag x-c*diag h)
    (p : polar x h=0) (v : 0<x.w^2+c*h.w^2) :
    diag h≤0 ∧ (diag h=0 → h.w=0) := by
  have b := squares x h c
  rw [p] at b
  have s := OrderedRing.sq_nonneg (a:=h.w*x.r-x.w*h.r)
  have t := OrderedRing.sq_nonneg (a:=h.w*x.s-x.w*h.s)
  have b1 := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.sq_nonneg (a:=h.w))
    (show 0≤diag x-c*diag h by grind)
  constructor
  · by_cases a : diag h≤0
    · exact a
    have := OrderedRing.mul_lt_mul_of_pos_left (show 0<diag h by grind) v
    grind
  · intro zero
    by_cases u : h.w=0
    · exact u
    rw [zero] at b q
    have := OrderedRing.mul_lt_mul_of_pos_left (OrderedRing.sq_pos u) q
    grind

theorem equality (L : List I) (f : I → K) (s : ∀ i∈L,f i≤0) :
    total L f≤0 ∧ (total L f=0 → ∀ i∈L,f i=0) := by
  induction L with
  | nil => simp [total];grind
  | cons i l ih =>
    rw [List.forall_mem_cons] at s
    obtain ⟨a,b⟩ := ih s.2
    have k := s.1
    rw [List.forall_mem_cons]
    rw [show total (i::l) f=f i+total l f by simp [total]]
    exact ⟨by grind,fun h => ⟨by grind,b (by grind)⟩⟩

theorem cancel (L : List I) (x h : I → Reading K) (c : K)
    (q : ∀ i∈L,0<diag (x i)-c*diag (h i)) (p : ∀ i∈L,polar (x i) (h i)=0)
    (v : ∀ i∈L,0<(x i).w^2+c*(h i).w^2)
    (z : total L (fun i => diag (h i))=0) :
    ∀ i∈L,(h i).w=0 := by
  have u := equality L (fun i => diag (h i)) (fun i a => (control (q i a) (p i a) (v i a)).1)
  exact fun i a => (control (q i a) (p i a) (v i a)).2 (u.2 z i a)
#print axioms cancel
end Frames39
