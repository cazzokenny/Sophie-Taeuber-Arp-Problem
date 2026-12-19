import Plus.Cones
/-! Signed path version of the four-tile obstruction.
An orientation agrees with the given one when the open positive-area
cone contains the original path and the new one. We require that every
nonzero nonnegative combination have positive signed area. The algebra
below verifies the two open convex cones in each corner plane.
-/
open Std Lean.Grind
namespace Orientation.Four
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
structure Path4 (K : Type) where
  a : K
  b : K
  t : K
  d : K
def blend (x y : Path4 K) (u v : K) : Path4 K :=
  ⟨u*x.a+v*y.a,u*x.b+v*y.b,u*x.t+v*y.t,u*x.d+v*y.d⟩
/-- Directed edge vectors are a p_i, b p_{i+1}, t r_{i+1}, d r_i.
The two coordinates of their sum must vanish. -/
def cl0 (x : Path4 K) :=
  x.a-x.b-x.t+2*x.d=0 ∧ x.b+5*x.t-x.d=0
def cl1 (x : Path4 K) :=
  -x.a-x.t-x.d=0 ∧ x.a-x.b-4*x.t+5*x.d=0
def cl2 (x : Path4 K) :=
  x.b+2*x.t-x.d=0 ∧ -x.a-x.t-4*x.d=0
/-- Twice signed area from the first two edges and their sum with the third. -/
def Q0 (x : Path4 K) := x.a*x.b + x.t*wedge (x.a-x.b) x.b (-1) 5
def Q1 (x : Path4 K) := x.a*x.b + x.t*wedge (-x.a) (x.a-x.b) (-1) (-4)
def Q2 (x : Path4 K) := x.a*x.b + x.t*wedge x.b (-x.a) 2 (-1)
def U0 : Path4 K := ⟨4,14,-2,4⟩
def U1 : Path4 K := ⟨1,14,-2,1⟩
def U2 : Path4 K := ⟨1,11,-5,1⟩
def same (Q : Path4 K → K) (x y : Path4 K) :=
  ∀ u v : K, 0 ≤ u → 0 ≤ v → 0 < u+v → 0 < Q (blend x y u v)
def prescribed (Q : Path4 K → K) (x y : Path4 K) (sign : Bool) :=
  0 < Q y ∧ (sign=true ↔ same Q x y)
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem bases : cl0 (U0 : Path4 K) ∧ cl1 (U1 : Path4 K) ∧ cl2 (U2 : Path4 K) ∧
    Q0 (U0 : Path4 K)=128 ∧ Q1 (U1 : Path4 K)=32 ∧ Q2 (U2 : Path4 K)=56 := by
  simp only [cl0,cl1,cl2,Q0,Q1,Q2,wedge,U0,U1,U2]
  grind
theorem sign0 (y : Path4 K) (h : cl0 y) (w : Bool) (p : prescribed Q0 U0 y w) :
    label 24 48 (2*y.b-y.a) (5*y.a+2*y.b) w := by
  have f (z : Path4 K) (l : cl0 z) : 9*Q0 z=(2*z.b-z.a)*(5*z.a+2*z.b) := by
    apply corner0 z.a z.b z.t _ _ rfl
    unfold cl0 at l;unfold wedge;grind
  have b := p.1; have e := f y h
  refine ⟨by grind,p.2.trans ?_⟩
  have d (u v : K) : 9*Q0 (blend U0 y u v) =
      (u*24+v*(2*y.b-y.a))*(u*48+v*(5*y.a+2*y.b)) := by
    have hc : cl0 (blend U0 y u v) := by simp only [cl0,blend,U0] at *;grind
    rw [f _ hc];dsimp only [blend,U0];grind
  constructor <;> intro hx u v hu hv hpos <;> have a := hx u v hu hv hpos <;>
    have := d u v <;> grind
theorem sign1 (y : Path4 K) (h : cl1 y) (w : Bool) (p : prescribed Q1 U1 y w) :
    label 12 24 (y.b-2*y.a) (10*y.a+y.b) w := by
  have f (z : Path4 K) (l : cl1 z) : 9*Q1 z=(z.b-2*z.a)*(10*z.a+z.b) := by
    apply corner1 z.a z.b z.t _ _ rfl
    unfold cl1 at l;unfold wedge;grind
  have b := p.1; have e := f y h
  refine ⟨by grind,p.2.trans ?_⟩
  have d (u v : K) : 9*Q1 (blend U1 y u v) =
      (u*12+v*(y.b-2*y.a))*(u*24+v*(10*y.a+y.b)) := by
    have hc : cl1 (blend U1 y u v) := by simp only [cl1,blend,U1] at *;grind
    rw [f _ hc];dsimp only [blend,U1];grind
  constructor <;> intro hx u v hu hv hpos <;> have a := hx u v hu hv hpos <;>
    have := d u v <;> grind
theorem sign2 (y : Path4 K) (h : cl2 y) (w : Bool) (p : prescribed Q2 U2 y w) :
    label 12 21 (y.a+y.b) (2*y.b-y.a) w := by
  have f (z : Path4 K) (l : cl2 z) : 9*Q2 z=2*(z.a+z.b)*(2*z.b-z.a) := by
    apply corner2 z.a z.b z.t _ _ rfl
    unfold cl2 at l;unfold wedge;grind
  have b := p.1; have e := f y h
  refine ⟨by grind,p.2.trans ?_⟩
  have d (u v : K) : 9*Q2 (blend U2 y u v) =
      2*(u*12+v*(y.a+y.b))*(u*21+v*(2*y.b-y.a)) := by
    have hc : cl2 (blend U2 y u v) := by simp only [cl2,blend,U2] at *;grind
    rw [f _ hc];dsimp only [blend,U2];grind
  constructor <;> intro hx u v hu hv hpos <;> have a := hx u v hu hv hpos <;>
    have := d u v <;> grind

/-- We impose no area, closure or sign restriction on the centre. Even
this larger set has no candidate. The free H covers both outer signs. -/
def cornerPaths (H : K) (w : Labels) :=
  ∃ x y z : Path4 K, cl0 x ∧ cl1 y ∧ cl2 z ∧
    x.a+z.b=H ∧ y.a+x.b=H ∧ z.a+y.b=H ∧
    prescribed Q0 U0 x w.1 ∧ prescribed Q1 U1 y w.2.1 ∧ prescribed Q2 U2 z w.2.2.1

theorem obstruction (H : K) (w : Labels) (hw : w ∈ bad) : ¬cornerPaths H w := by
  rintro ⟨x,y,z,hx,hy,hz,a,b,c,p,q,r⟩
  apply impossible (⟨H,z.b,x.b,y.b⟩ : SignedFrame K) w hw
  simp only [signs]
  rw [show H-z.b=x.a by grind, show H-x.b=y.a by grind,show H-y.b=z.a by grind]
  exact ⟨sign0 _ hx _ p, sign1 _ hy _ q, sign2 _ hz _ r⟩

#print axioms bases
#print axioms obstruction
end Orientation.Four
