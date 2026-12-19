import Plus.SkewSquare
open Std Lean.Grind
namespace Frames39
set_option maxHeartbeats 1150000
variable {K I : Type} [CommRing K]
def diff (x y : I → K) := fun i => x i-y i
/-- A normalized affine slice, its translation space, two residual
coordinates per slot (zeros permitted), and an alternating pairing.
Only the difference laws needed by the proofs are required. -/
structure Slice (I K : Type) [CommRing K] where
  faces : List I
  all : ∀ i,i∈faces
  points : (I → K) → Prop
  dirs : (I → K) → Prop
  parallel : ∀ x y, points x → points y → dirs (diff x y)
  R : (I → K) → I → K
  S : (I → K) → I → K
  omega : (I → K) → (I → K) → K
  rowR : ∀ x y i, R (diff x y) i=R x i-R y i
  rowS : ∀ x y i, S (diff x y) i=S x i-S y i
  skew : ∀ v, dirs v → omega v v=0
  linear : ∀ v x y, omega v (diff x y)=omega v x-omega v y

namespace Slice
variable (m : Slice I K)
def atRow (x z : I → K) (i : I) : Reading K := ⟨x i,z i,m.R x i,m.S x i⟩
def form (v x z : I → K) (i : I) :=
  v i*z i-m.R v i*m.R x i-m.S v i*m.S x i
def tests (x z : I → K) :=
  ∀ v,m.dirs v → total m.faces (m.form v x z)=m.omega v x

variable {m} {x y z b h t : I → K} {A : K}
theorem tests.difference (a : m.tests x z) (b1 : m.tests y b) :
    m.tests (diff x y) (diff z b) := by
  intro v hv
  have e : m.form v (diff x y) (diff z b)=fun i => m.form v x z i-m.form v y b i := by
    funext i
    unfold form;rw [m.rowR,m.rowS];unfold diff;grind
  rw [e,sumDiff,a v hv,b1 v hv,m.linear]

theorem tests.zero (a : m.tests h t) (g : m.dirs h) :
    total m.faces (fun i => diag (m.atRow h t i))=0 :=
  (a h g).trans (m.skew _ g)

structure RealRoot (m : Slice I K) (A : K) (x z : I → K) : Prop where
  normalized : m.points x
  finite : ∀ i,x i≠0
  area : ∀ i,diag (m.atRow x z i)=A
  eqns : m.tests x z
structure ComplexRoot (m : Slice I K) (A : K) (x z h t : I → K) : Prop where
  normalized : m.points x
  imaginary : m.dirs h
  finite : ∀ i,x i≠0 ∨ h i≠0
  realArea : ∀ i,diag (m.atRow x z i)-diag (m.atRow h t i)=A
  imagArea : ∀ i,polar (m.atRow x z i) (m.atRow h t i)=0
  realTest : m.tests x z
  imagTest : m.tests h t
def Linearized (m : Slice I K) (x z h t : I → K) :=
  m.dirs h ∧ m.tests h t ∧ ∀ i,polar (m.atRow x z i) (m.atRow h t i)=0

theorem atDiff (m : Slice I K) (x z y b : I → K) (i : I) :
    m.atRow (diff x y) (diff z b) i=sub (m.atRow x z i) (m.atRow y b i) := by
  unfold atRow;rw [m.rowR,m.rowS];rfl
theorem zeroR (m : Slice I K) (h : I → K) (g : ∀ i,h i=0) (i : I) :
    m.R h i=0 ∧ m.S h i=0 := by
  have t : diff h h=h := by funext j;unfold diff;rw [g j];grind
  have r := m.rowR h h i;have s := m.rowS h h i;rw [t] at r s;grind
#print axioms tests.difference
end Slice
end Frames39
