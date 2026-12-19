import Std
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

structure H (K : Type) where
  s : K
  t : K
  u : K
  v : K

/-- A Gaussian column, in coordinates (a+bi,c+di). -/
structure Col (K : Type) where
  a : K
  b : K
  c : K
  d : K

def zi (x : K) := ∃ a : Int, x=(a:K)
def L (x : Col K) := zi x.a ∧ zi x.b ∧ zi x.c ∧ zi x.d
def N (a b : K) := a^2+b^2
def D (x y : Col K) :=
  N (x.a*y.c-x.b*y.d-x.c*y.a+x.d*y.b) (x.a*y.d+x.b*y.c-x.c*y.b-x.d*y.a)
def E : Col K := ⟨1,0,0,0⟩
def F : Col K := ⟨0,0,1,0⟩
def G : Col K := ⟨-1,0,1,0⟩
def bar (x : Col K) : Col K := ⟨x.a,-x.b,x.c,-x.d⟩
def mix (x y z : Col K) : Col K :=
  ⟨x.a*z.a-x.b*z.b+y.a*z.c-y.b*z.d,x.b*z.a+x.a*z.b+y.b*z.c+y.a*z.d,
   x.c*z.a-x.d*z.b+y.c*z.c-y.d*z.d,x.d*z.a+x.c*z.b+y.d*z.c+y.c*z.d⟩
def H.det (h : H K) := h.s*h.t-h.u^2-h.v^2
def H.r (h : H K) := h.s+h.t-2*h.u
def H.conj (h : H K) : H K := ⟨h.s,h.t,h.u,-h.v⟩
def H.Q (h : H K) (x : Col K) :=
  h.s*N x.a x.b + h.t*N x.c x.d + 2*h.u*(x.a*x.c+x.b*x.d)+2*h.v*(x.b*x.c-x.a*x.d)
def H.Pos (h : H K) := 0<h.s ∧ 0<h.det
def H.Tile (h : H K) := h.Pos ∧ 0<h.t ∧ 0≤h.u+h.v ∧ 0≤h.u-h.v ∧
  h.u+h.v≤h.s ∧ h.u-h.v≤h.s ∧ h.u+h.v≤h.t ∧ h.u-h.v≤h.t
def H.Reduced (h : H K) := 0<h.s ∧ h.s≤h.t ∧ 2*h.u≤h.s ∧ 0≤h.v ∧ h.v≤h.u

/-- Equality of the two Hermitian forms after a Gaussian unimodular change of basis.
The test D = 1 says the Gaussian determinant has norm one. -/
def GL (h k : H K) := ∃ x y, L x ∧ L y ∧ D x y=1 ∧ ∀ z, k.Q z=h.Q (mix x y z)
def Rel (h k : H K) := GL h k ∨ GL h.conj k

theorem zi.add {a b : K} (x : zi a) (y : zi b) : zi (a+b) := by
  obtain ⟨i,rfl⟩ := x;obtain ⟨j,rfl⟩ := y;exact ⟨i+j,(Ring.intCast_add ..).symm⟩
theorem zi.sub {a b : K} (x : zi a) (y : zi b) : zi (a-b) := by
  obtain ⟨i,rfl⟩ := x;obtain ⟨j,rfl⟩ := y;exact ⟨i-j,(Ring.intCast_sub ..).symm⟩
theorem zi.mul {a b : K} (x : zi a) (y : zi b) : zi (a*b) := by
  obtain ⟨i,rfl⟩ := x;obtain ⟨j,rfl⟩ := y;exact ⟨i*j,(Ring.intCast_mul ..).symm⟩
theorem zi.neg {a : K} (x : zi a) : zi (-a) := by
  obtain ⟨i,rfl⟩ := x;exact ⟨-i,(Ring.intCast_neg ..).symm⟩
theorem z0 : zi (0:K) := ⟨0,Ring.intCast_zero.symm⟩
theorem z1 : zi (1:K) := ⟨1,Ring.intCast_one.symm⟩
theorem lE : L (E : Col K) := ⟨z1,z0,z0,z0⟩
theorem lF : L (F : Col K) := ⟨z0,z0,z1,z0⟩
theorem lG : L (G : Col K) := ⟨z1.neg,z0,z1,z0⟩
theorem L.barred {x : Col K} (u : L x) : L (bar x) :=
  ⟨u.1,u.2.1.neg,u.2.2.1,u.2.2.2.neg⟩
theorem L.mixed {x y z : Col K} (a : L x) (b : L y) (c : L z) : L (mix x y z) := by
  obtain ⟨e,f,g,h⟩ := a;obtain ⟨i,j,k,l⟩ := b;obtain ⟨m,n,o,p⟩ := c
  exact ⟨(((e.mul m).sub (f.mul n)).add (i.mul o)).sub (j.mul p),
    (((f.mul m).add (e.mul n)).add (j.mul o)).add (i.mul p),
    (((g.mul m).sub (h.mul n)).add (k.mul o)).sub (l.mul p),
    (((h.mul m).add (g.mul n)).add (l.mul o)).add (k.mul p)⟩

theorem dMix (x y z w : Col K) : D (mix x y z) (mix x y w)=D x y*D z w := by
  let re (u v : Col K) := u.a*v.c-u.b*v.d-u.c*v.a+u.d*v.b
  let im (u v : Col K) := u.a*v.d+u.b*v.c-u.c*v.b-u.d*v.a
  have p : re (mix x y z) (mix x y w)=re x y*re z w-im x y*im z w := by
    simp only [re,im,mix];grind
  have q : im (mix x y z) (mix x y w)=re x y*im z w+im x y*re z w := by
    simp only [re,im,mix];grind
  have r (a b c d : K) : N (a*c-b*d) (a*d+b*c)=N a b*N c d := by unfold N;grind
  change N (re (mix x y z) (mix x y w)) (im (mix x y z) (mix x y w))=_
  rw [p,q];exact r _ _ _ _
theorem qE (h : H K) : h.Q E=h.s := by simp only [H.Q,E,N];grind
theorem qF (h : H K) : h.Q F=h.t := by simp only [H.Q,F,N];grind
theorem qG (h : H K) : h.Q G=h.r := by simp only [H.Q,G,H.r,N];grind
theorem qBar (h : H K) (x : Col K) : h.conj.Q x=h.Q (bar x) := by
  simp only [H.Q,H.conj,bar,N];grind
theorem twice (h : H K) : h.conj.conj=h := by
  cases h;simp only [H.conj,H.mk.injEq];grind
theorem mixE (x y : Col K) : mix x y E=x := by
  cases x;simp only [mix,E,Col.mk.injEq];grind
theorem mixF (x y : Col K) : mix x y F=y := by
  cases y;simp only [mix,F,Col.mk.injEq];grind
end Shape24
