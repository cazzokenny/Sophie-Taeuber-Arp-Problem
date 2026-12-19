import Plus.WidthSlots
open Std Lean.Grind
namespace Drift
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]
def lin (x : K) (u : V K) (y : K) (w : V K) : V K :=
  ⟨x*u.x+y*w.x,x*u.y+y*w.y,x*u.z+y*w.z,x*u.v+y*w.v⟩
def S (u : V K) := u.x+u.y+u.z
def slot (u : V K) := u.x-u.v
def dual (K : Type) [Field K] : V K := ⟨-1,1,1,1⟩
theorem expansion (x : K) (u : V K) (y : K) (w : V K) :
    Q (lin x u y w)=x^2*Q u+y^2*Q w+x*y*mixedQ u w := by
  simp only [lin,mixedQ,Q];grind
theorem expandM (u : V K) (x : K) (j : V K) (y : K) (k : V K) :
    mixedQ u (lin x j y k)=x*mixedQ u j + y*mixedQ u k := by
  simp only [lin,mixedQ];grind
theorem diag (u : V K) : mixedQ u u=2*Q u := by simp only [mixedQ,Q];grind
theorem eval (u : V K) : mixedQ u (dual K)=2*slot u := by
  simp only [dual,slot,mixedQ];grind
theorem switch (u w : V K) : mixedQ u w=mixedQ w u := by simp only [mixedQ];grind
theorem dualQ : Q (dual K) = -2 := by simp only [dual,Q];grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem squareBound (u : V K) : 3*Q u≤(S u)^2 := by
  have := OrderedRing.sq_nonneg (a:=u.x-u.y)
  have := OrderedRing.sq_nonneg (a:=u.y-u.z)
  have := OrderedRing.sq_nonneg (a:=u.z-u.x)
  have := OrderedRing.sq_nonneg (a:=u.v)
  unfold S Q;grind

theorem orthogonal {u w : V K} (hu : 0<Q u) (h : mixedQ u w=0) :
    Q w≤0 := by
  have p := squareBound (lin (S w) u (-S u) w)
  have k : S (lin (S w) u (-S u) w)=0 := by simp only [S,lin];grind
  rw [k,expansion,h] at p
  have q := squareBound u
  have x := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=S w)) (show 0≤Q u by grind)
  by_cases g : Q w≤0
  · exact g
  have := OrderedRing.mul_pos (show 0<(S u)^2 by grind) (show 0<Q w by grind)
  grind

theorem projection {u w : V K} (hu : 0<Q u) (h : mixedQ u w=0) :
    Q u*(slot w)^2 ≤ -(Q w)*(2*Q u+(slot u)^2) := by
  let z := lin (Q u) (dual K) (-slot u) u
  have u0 : mixedQ u z=0 := by unfold z;rw [expandM,eval,diag];grind
  have w0 : mixedQ w z=2*Q u*slot w := by
    unfold z;rw [expandM,eval,switch w u,h];grind
  have z0 : Q z= -(Q u)*(2*Q u+(slot u)^2) := by
    unfold z;rw [expansion,dualQ,switch (dual K) u,eval];grind
  let g := 2*Q u+(slot u)^2
  have j : 0<g := by have := OrderedRing.sq_nonneg (a:=slot u);unfold g;grind
  have l := orthogonal (w:=lin g w (slot w) z) hu (by rw [expandM,h,u0];grind)
  rw [expansion,w0,z0] at l
  change Q u*slot w^2 ≤ -(Q w)*g
  by_cases k : Q u*slot w^2 ≤ -(Q w)*g
  · exact k
  have := OrderedRing.mul_lt_mul_of_pos_left (show -(Q w)*g<Q u*slot w^2 by grind) j
  unfold g at *;grind

theorem slotEstimate {u w : V K} {A D : K} (a : Q u=A) (b : Q w=A)
    (l : 0<A) (d : distance u w=D) (p : 0≤D) :
    (4*A+D)*(slot u-slot w)^2 ≤ D*(2*(4*A+D)+(slot u+slot w)^2) := by
  have r : Q (lin 1 u 1 w)=4*A+D := by rw [expansion];unfold distance at d;grind
  have t : Q (subV u w)= -D := by rw [dist] at d;grind
  have f : mixedQ (lin 1 u 1 w) (subV u w)=0 := by
    simp only [mixedQ,lin,subV];unfold Q at a b;grind
  have k := projection (show 0<Q (lin 1 u 1 w) by grind) f
  rw [r,t] at k
  simp only [slot,lin,subV] at k ⊢;grind
#print axioms slotEstimate
end Drift
