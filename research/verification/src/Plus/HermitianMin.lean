import Plus.HermitianDet
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {h : H K} {x y : Col K} {a b : K}

theorem spl (z : zi a) : a≤ -1 ∨ a=0 ∨ 1≤a := by
  obtain ⟨i,rfl⟩ := z
  by_cases f : i≤ -1
  · have u := OrderedRing.nonpos_intCast_of_nonpos (R:=K) (i+1) (by omega)
    rw [Ring.intCast_add,Ring.intCast_one] at u;grind
  by_cases g : 1≤i
  · have u := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (i-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at u;grind
  have := show i=0 by omega
  rw [this,Ring.intCast_zero];grind
theorem zi.sq (z : zi a) : a=0 ∨ 1≤a^2 := by
  rcases spl z with l|l|l
  · have := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤ -a by grind) (show 0≤ -a by grind)
    grind
  · exact .inl l
  have := OrderedRing.mul_le_mul_of_nonneg_right l (show 0≤a by grind)
  grind
theorem zi.low (z : zi a) : -a^2≤a := by
  rcases spl z with l|l|l
  · have := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤ -a by grind) (show 0≤ -a by grind)
    grind
  · rw [l];grind
  have := OrderedRing.sq_nonneg (a:=a);grind
theorem normSplit (i : zi a) (j : zi b) : (a=0 ∧ b=0) ∨ N a b=1 ∨ 2≤N a b := by
  have t : zi (N a b-1) := by
    rw [show N a b-1=a*a+b*b-1 by unfold N;grind]
    exact ((i.mul i).add (j.mul j)).sub z1
  have := spl t;have := i.sq;have := j.sq
  have := OrderedRing.sq_nonneg (a:=a);have := OrderedRing.sq_nonneg (a:=b)
  unfold N at *;grind

theorem boundS (h : H K) (x : Col K) : h.det*N x.c x.d≤h.s*h.Q x := by
  have a := OrderedRing.sq_nonneg (a:=h.s*x.a+h.u*x.c-h.v*x.d)
  have b := OrderedRing.sq_nonneg (a:=h.s*x.b+h.v*x.c+h.u*x.d)
  simp only [H.det,H.Q,N];grind
theorem boundT (h : H K) (x : Col K) : h.det*N x.a x.b≤h.t*h.Q x := by
  have a := OrderedRing.sq_nonneg (a:=h.t*x.c+h.u*x.a+h.v*x.b)
  have b := OrderedRing.sq_nonneg (a:=h.t*x.d-h.v*x.a+h.u*x.b)
  simp only [H.det,H.Q,N];grind

theorem H.Reduced.sizes (g : h.Reduced) : h.s≤h.t ∧ h.t≤h.r ∧ 0<h.det := by
  unfold H.Reduced at g
  have := OrderedRing.mul_le_mul_of_nonneg_left (show h.v≤h.u by grind) (show 0≤h.v by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show h.v≤h.u by grind) (show 0≤h.u by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 2*h.u≤h.s by grind) (show 0≤h.u by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 2*h.u≤h.s by grind) (show 0≤h.s by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left (show h.s≤h.t by grind) (show 0≤h.s by grind)
  have := OrderedRing.mul_lt_mul_of_pos_left g.1 g.1
  unfold H.r H.det;grind
theorem large (g : h.Reduced) (z : 2≤N x.c x.d) : h.r≤h.Q x := by
  have e := g.sizes.2.2
  have f := OrderedRing.mul_le_mul_of_nonneg_left z (Std.le_of_lt e)
  have j := boundS h x
  unfold H.Reduced at g
  have := OrderedRing.mul_le_mul_of_nonneg_left (show h.v≤h.u by grind) (show 0≤h.v by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show h.v≤h.u by grind) (show 0≤h.u by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 2*h.u≤h.s by grind) (show 0≤h.u by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left (show h.s≤h.t by grind) (show 0≤h.s by grind)
  by_cases b : h.r≤h.Q x
  · exact b
  have := OrderedRing.mul_lt_mul_of_pos_left (show h.Q x<h.r by grind) g.1
  unfold H.r H.det at *;grind

theorem unitBound (g : h.Reduced) (l : L x) (a : 1≤N x.a x.b) (b : N x.c x.d=1) :
    h.r≤h.Q x := by
  let u := x.a*x.c+x.b*x.d
  let v := x.b*x.c-x.a*x.d
  obtain ⟨i,j,k,m⟩ := l
  have i1 : zi u := (i.mul k).add (j.mul m)
  have i2 : zi v := (j.mul k).sub (i.mul m)
  have e : u^2+v^2=N x.a x.b := by
    rw [← Semiring.mul_one (N x.a x.b),←b]
    unfold u v N;grind
  have t : h.Q x=h.s*N x.a x.b+h.t+2*h.u*u+2*h.v*v := by
    unfold H.Q;rw [b];unfold u v;grind
  unfold H.Reduced at g
  have := OrderedRing.mul_le_mul_of_nonneg_left i1.low (show 0≤h.u by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left i2.low (show 0≤h.v by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show h.v≤h.u by grind) (OrderedRing.sq_nonneg (a:=v))
  have := OrderedRing.mul_le_mul_of_nonneg_left a (show 0≤h.s-2*h.u by grind)
  have := congrArg (fun w : K => h.u*w) e
  dsimp only at this
  unfold H.r;grind
end Shape24
