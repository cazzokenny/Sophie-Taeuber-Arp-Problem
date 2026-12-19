import Plus.SkewRecover
open Std Lean.Grind
namespace Frames39
set_option maxHeartbeats 1200000
variable {K I : Type} [Field K]
variable {m : Slice I K} {x z h : I → K} {A : K}
namespace Slice
def B (m : Slice I K) (A : K) (x : I → K) :=
  fun i => (A+(m.R x i)^2+(m.S x i)^2)*(x i)⁻¹
def dB (m : Slice I K) (A : K) (x h : I → K) :=
  fun i => (2*(m.R x i*m.R h i+m.S x i*m.S h i)-h i*m.B A x i)*(x i)⁻¹
def reduced (m : Slice I K) (A : K) (x : I → K) :=
  m.points x ∧ (∀ i,x i≠0) ∧ m.tests x (m.B A x)

theorem evalB (m : Slice I K) (A : K) (w : ∀ i,x i≠0) (i : I) :
    diag (m.atRow x (m.B A x) i)=A := by
  have k := Field.inv_mul_cancel (w i)
  dsimp only [diag,atRow,B]
  rw [show x i*((A+m.R x i^2+m.S x i^2)*(x i)⁻¹)=
        (A+m.R x i^2+m.S x i^2)*((x i)⁻¹*x i) by grind,k]
  grind

theorem evalDerivative (m : Slice I K) (A : K) (w : ∀ i,x i≠0) (h : I → K) (i : I) :
    polar (m.atRow x (m.B A x) i) (m.atRow h (m.dB A x h) i)=0 := by
  have k := Field.inv_mul_cancel (w i)
  dsimp only [polar,atRow,dB]
  let y := 2*(m.R x i*m.R h i+m.S x i*m.S h i)-h i*m.B A x i
  rw [show x i*(y*(x i)⁻¹)=y*((x i)⁻¹*x i) by grind,k]
  unfold y;grind

theorem reduced.root (r : m.reduced A x) : m.RealRoot A x (m.B A x) :=
  ⟨r.1,r.2.1,m.evalB _ r.2.1,r.2.2⟩

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem jacobian (a : 0<A) (r : m.reduced A x) (d : m.dirs h)
    (ker : m.tests h (m.dB A x h)) : ∀ i,h i=0 :=
  (nonsingular a r.root ⟨d,ker,m.evalDerivative _ r.2.1 h⟩).1

theorem formula (r : m.RealRoot A x z) : z=m.B A x := by
  funext i
  have l := r.area i;have k := m.evalB A r.finite i
  dsimp only [diag,atRow] at l k
  have := nonzeroProduct (r.finite i) (show x i*(z i-m.B A x i)=0 by grind)
  grind
end Slice
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem Model.widths (M : Model m) (norm : total m.faces (fun _ => A)=3) :
    m.reduced A x ↔ ∃ q,M.W q=x ∧ M.solves A q := by
  constructor
  · intro r
    obtain ⟨q,w,_,a⟩ := (M.equivalent norm).mp r.root
    exact ⟨q,w,a⟩
  rintro ⟨q,rfl,s⟩
  have h : m.RealRoot A (M.W q) (M.Z q) := (M.equivalent norm).mpr ⟨q,rfl,rfl,s⟩
  exact ⟨h.normalized,h.finite,by rw [←Slice.formula h];exact h.eqns⟩

theorem Model.originalReal (M : Model m) (norm : total m.faces (fun _ => A)=3)
    {b c : I → K} (a : 0<A) (r : m.ComplexRoot A x z b c) :
    (∀ i,b i=0) ∧ (∀ i,c i=0) ∧ ∃ q,M.W q=x ∧ M.Z q=z ∧ M.solves A q := by
  obtain ⟨i,j,g⟩ := Slice.reality a r
  exact ⟨i,j,(M.equivalent norm).mp g⟩
#print axioms Slice.jacobian
#print axioms Model.widths
#print axioms Model.originalReal
end Frames39
