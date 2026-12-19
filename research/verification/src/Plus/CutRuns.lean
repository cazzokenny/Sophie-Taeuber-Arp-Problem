import Plus.CutRays
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def Run (F : Int → Int) (a b : Int) :=
  ∀ i j,a≤i → i≤j → j≤b → F j-F i=j-i

theorem runOfSteps (h : ∀ i,a≤i → i<b → F (i+1)=F i+1) : Run F a b := by
  intro i j u v w
  have x := span (f:=fun n => F n-n) v (by
    intro n o d;dsimp only;have := h n (by omega) (by omega);omega)
  dsimp only at x;omega

theorem runU (H : Data p s k ps C D) (m : q∈ps) (v : moves q) (a : q.c≤y) (b : y<q.d) :
    Run (U ps s y) (leftAt q y) (rightAt q y) := by
  apply runOfSteps
  intro i j l
  have := contained H m v a (by omega)
  unfold firstX at this
  rw [(Path20.next (show -s≤i by omega) ps y).1,visited H m v ((sliceU v).mpr ⟨a,b,j,l⟩)]

theorem runV (H : Data p s k ps C D) (m : q∈ps) (v : moves q) (a : q.c<y) (b : y≤q.d) :
    Run (V ps s y) (leftAt q y) (rightAt q y) := by
  apply runOfSteps
  intro i j l
  have := contained H m v (y:=y) (by omega) b
  unfold firstX at this
  rw [(Path20.next (show -s≤i by omega) ps y).2,visited H m v ((sliceV v).mpr ⟨a,b,j,l⟩)]

/-- An uninterrupted run cannot pass a cut with more physical space
than active slots on that side. -/
theorem protect (f : Filled s y L R F) (h : Run F a b) (u : a≤x) (v : x<b)
    (d : L≤F x) (e : F x<F s-R)
    (l : F x+firstX s y<x) (r : x+F s-F x<lastX s y) :
    firstX s y+L≤a ∧ b≤lastX s y-R := by
  have := f.gates
  constructor
  · by_cases n : a≤firstX s y+L
    · have := h (firstX s y+L) x n (by omega) (by omega);omega
    omega
  by_cases n : lastX s y-R≤b
  · have := h x (lastX s y-R) u (by omega) n;omega
  omega

variable (B : Bands p s k ps C D L R)
include B

theorem crossing (m : q∈ps) (v : moves q) (a : q.c<0) (b : 0<q.d) :
    inner s L R q := by
  unfold inner
  rcases v with h|h
  · have := forceX B m h;unfold alongX at h;omega
  have := forceZ B m h;unfold alongZ at h;omega

theorem protectAll (m : q∈ps) (v : moves q) (h : firstX s y+L≤leftAt q y ∧
    rightAt q y≤lastX s y-R) : inner s L R q := by
  unfold inner
  unfold firstX lastX leftAt rightAt at h
  by_cases r : alongX q
  · rw [if_pos r,if_pos r] at h
    have := forceX B m r;unfold alongX at r;omega
  rw [if_neg r,if_neg r] at h
  have z := Or.resolve_left v r
  have := forceZ B m z;unfold alongZ at z;omega
end Cut20
