import Plus.SkewResult
import Plus.Simple
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Octant
set_option maxHeartbeats 1550000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem positiveRoot (lub : completeOrder K) {a : K} (pa : 0<a) :
    ∃ t,0<t ∧ t^2=a := by
  have cont (x : K) : near (fun t => (x+t)^2) := by
    have k : near (fun t => x+t) := by
      rw [show (fun t => x+t)=(fun t => x+t*1) by funext;grind]
      exact affineNear _ _
    simpa only [Semiring.pow_two] using k.mul k
  obtain ⟨x,h,k⟩ := lub (fun t => t^2≤a)
    ⟨0,by grind⟩ ⟨a+1,by
      intro y w
      by_cases t : y≤a+1
      · exact t
      have := OrderedRing.mul_lt_mul_of_pos_left (show 1<y by grind) (show 0<y by grind);grind⟩
  have z : 0≤x := h 0 (by grind)
  have l : a≤x^2 := by
    by_cases u : a≤x^2
    · exact u
    obtain ⟨s,t,p,q,b⟩ := cont x (-1) a (by grind)
    obtain ⟨y,y0,yt⟩ := between q
    have := b y (by grind) yt
    have := h (x+y) (by grind);grind
  have w : x^2≤a := by
    by_cases u : x^2≤a
    · exact u
    obtain ⟨s,t,p,q,b⟩ := cont x 1 (-a) (by grind)
    have v : 0<x := by by_cases d : x=0; all_goals grind
    classical
    obtain ⟨y,ys,yn⟩ := between (show (if s< -x then -x else s)<0 by grind)
    have g := b y (by grind) (by grind)
    have r := k (x+y) (by
      intro c hc
      by_cases m : c≤x+y
      · exact m
      have := OrderedRing.mul_lt_mul_of_pos_left (show x+y<c by grind) (show 0<x+y by grind)
      have := OrderedRing.mul_lt_mul_of_pos_right (show x+y<c by grind) (show 0<c by grind)
      grind)
    grind
  refine ⟨x,?_,by grind⟩
  by_cases d : x=0
  · rw [d] at l;grind
  grind

def signs (s : Vec I K) := ∀ i,s i=1 ∨ s i= -1
def cone (s x : Vec I K) := ∀ i,0≤s i*x i
def strict (s x : Vec I K) := ∀ i,0<s i*x i
theorem convexCone (s : Vec I K) : convex (cone s) := by
  intro x y t h u l g i
  have := OrderedRing.mul_le_mul_of_nonneg_left (h i) (show 0≤1-t by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left (u i) l
  unfold segment move diff;grind

variable {s x y : Vec I K}
theorem aligned (hs : signs s) (a : strict s x) (b : strict s y) (i : I) : 0<x i*y i := by
  have := OrderedRing.mul_lt_mul_of_pos_left (a i) (b i)
  rcases hs i with z|z <;> rw [z] at this <;> grind
end Octant
