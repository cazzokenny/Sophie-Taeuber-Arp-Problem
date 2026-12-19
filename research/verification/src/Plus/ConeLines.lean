import Plus.ConeLabels
open Std Lean.Grind
namespace Orientation.Four
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Bare support parameters. The second and third normal signs can
be changed by negating the corresponding free variable. -/
structure Lines (K : Type) where
  H : K
  A : K
  B : K
  D : K
structure Points (K : Type) where
  e0 : K × K
  e1 : K × K
  e2 : K × K
  c0 : K × K
  c1 : K × K
  c2 : K × K

namespace Lines
def vertex0 (l : Lines K) : K × K := (l.H,0)
def vertex1 (l : Lines K) : K × K := (0,l.H)
def vertex2 (_ : Lines K) : K × K := (0,0)
def radial0 (l : Lines K) (p : K × K) := p.1+2*p.2=l.A
def radial1 (l : Lines K) (p : K × K) := 5*p.1+p.2=l.B
def radial2 (l : Lines K) (p : K × K) := -4*p.1+p.2=l.D
def meets (l : Lines K) (p : Points K) :=
  p.e0.2=0 ∧ p.e1.1+p.e1.2=l.H ∧ p.e2.1=0 ∧
  l.radial0 p.e0 ∧ l.radial1 p.e1 ∧ l.radial2 p.e2 ∧
  l.radial0 p.c0 ∧ l.radial2 p.c0 ∧
  l.radial0 p.c1 ∧ l.radial1 p.c1 ∧
  l.radial1 p.c2 ∧ l.radial2 p.c2

def contacts (l : Lines K) : Points K :=
  ⟨(l.A,0),((l.B-l.H)*4⁻¹,(5*l.H-l.B)*4⁻¹),(0,l.D),
   ((l.A-2*l.D)*9⁻¹,(4*l.A+l.D)*9⁻¹),
   ((2*l.B-l.A)*9⁻¹,(5*l.A-l.B)*9⁻¹),
   ((l.B-l.D)*9⁻¹,(4*l.B+5*l.D)*9⁻¹)⟩

theorem intersections (l : Lines K) : l.meets l.contacts := by
  have := Field.mul_inv_cancel (show (4:K)≠0 by grind)
  have := Field.mul_inv_cancel (show (9:K)≠0 by grind)
  simp only [meets,radial0,radial1,radial2,contacts]
  grind

theorem unique (l : Lines K) (p : Points K) (h : l.meets p) : p=l.contacts := by
  have hh := l.intersections
  simp only [meets,radial0,radial1,radial2] at h hh
  generalize l.contacts = q at *
  cases p; cases q; simp only at *
  congr <;> apply Prod.ext <;> grind

def x (l : Lines K) (p : Points K) : Path4 K :=
  ⟨l.H-p.e0.1,p.e1.2,p.e1.1-p.c1.1,p.c1.2-p.e0.2⟩
def y (l : Lines K) (p : Points K) : Path4 K :=
  ⟨p.e1.1,l.H-p.e2.2,p.e2.1-p.c2.1,p.c2.1-p.e1.1⟩
def z (_ : Lines K) (p : Points K) : Path4 K :=
  ⟨p.e2.2,p.e0.1,p.e0.2-p.c0.2,p.c0.1-p.e2.1⟩
def centre (_ : Lines K) (p : Points K) : Path4 K :=
  ⟨p.c0.2-p.c1.2,p.c1.1-p.c2.1,p.c2.1-p.c0.1,0⟩

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem boundary (l : Lines K) (p : Points K) (h : l.meets p) :
    (l.x p).a+(l.z p).b=l.H ∧ (l.y p).a+(l.x p).b=l.H ∧ (l.z p).a+(l.y p).b=l.H := by
  simp only [meets,x,y,z] at *;grind

theorem closed (l : Lines K) (p : Points K) (h : l.meets p) :
    cl0 (l.x p) ∧ cl1 (l.y p) ∧ cl2 (l.z p) ∧ cl3 (l.centre p) := by
  simp only [cl0,cl1,cl2,cl3,meets,radial0,radial1,radial2,x,y,z,centre] at *;grind

def original : Lines K := ⟨15,11,19,1⟩
def initial : Points K := ⟨(11,0),(1,14),(0,1),(1,5),(3,4),(2,9)⟩
theorem layout :
    let l : Lines K := original
    l.contacts=initial ∧ l.x initial=U0 ∧ l.y initial=U1 ∧ l.z initial=U2 ∧ l.centre initial=U3 := by
  dsimp only
  refine ⟨(unique _ _ ?_).symm,?_,?_,?_,?_⟩
  · simp only [original,initial,meets,radial0,radial1,radial2];grind
  all_goals dsimp only [original,initial,x,y,z,centre,U0,U1,U2,U3];congr <;> grind

#print axioms layout
#print axioms intersections
end Lines
end Orientation.Four
