import Plus.SkewDescent
open Std Lean.Grind Orientation.Four
namespace Frames39
open Minty Slice
set_option maxHeartbeats 1700000
variable {K I : Type} [Field K]

namespace Support
variable (D : Support I K)
def raw (q : Vec I K) (i : I) : Reading K := ⟨D.W q i,D.Z q i,D.R q i,D.S q i⟩
def equalAreas (A : K) (q : Vec I K) :=
  D.side q=1 ∧ (∀ i,D.W q i≠0) ∧ ∀ i,diag (D.raw q i)=A
def complexAreas (A : K) (q r : Vec I K) :=
  D.side q=1 ∧ D.side r=0 ∧ (∀ i,D.W q i≠0 ∨ D.W r i≠0) ∧
    (∀ i,diag (D.raw q i)-diag (D.raw r i)=A) ∧
    ∀ i,polar (D.raw q i) (D.raw r i)=0
end Support

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {D : Support I K} {x z h t : Vec I K} {A : K}

namespace Lift
variable (H : Lift D)

theorem agree (q : Vec I K) : H.plane.atRow (D.W q) (D.Z q)=D.raw q := by
  obtain ⟨r,s⟩ := H.readings q;funext i;unfold atRow;rw [r,s];rfl
theorem exact (A : K) (q : Vec I K) : H.model.solves A q ↔ D.equalAreas A q := by
  change (D.side q=1 ∧ (∀ i,D.W q i≠0) ∧ ∀ i,diag (H.plane.atRow (D.W q) (D.Z q) i)=A) ↔ _
  rw [H.agree];rfl
theorem eqns (norm : total D.L (fun _ => A)=3) :
    H.plane.reduced A x ↔ ∃ q,D.W q=x ∧ D.equalAreas A q := by
  rw [H.model.widths norm];simp only [H.exact];rfl

theorem project {q r : Vec I K} (a : D.complexAreas A q r) :
    H.plane.ComplexRoot A (D.W q) (D.Z q) (D.W r) (D.Z r) := by
  obtain ⟨u,v,n,b,g⟩ := a
  refine ⟨⟨q,rfl,u⟩,⟨r,rfl,v⟩,n,?_,?_,?_,?_⟩
  · rw [H.agree,H.agree];exact b
  · rw [H.agree,H.agree];exact g
  · exact fun i k => (H.model.descent q i k).symm
  · exact fun i k => (H.model.descent r i k).symm

theorem complexEquivalence (a : 0<A) (norm : total D.L (fun _ => A)=3) :
    H.plane.ComplexRoot A x z h t ↔
    ∃ q r,D.complexAreas A q r ∧ D.W q=x ∧ D.Z q=z ∧ D.W r=h ∧ D.Z r=t := by
  constructor
  · intro y
    obtain ⟨l,b,g⟩ := reality a y
    obtain ⟨q,e,d,s⟩ := (H.model.equivalent norm).mp g
    let r : Vec I K := fun _ => 0
    have w : D.W r=h := by funext i;rw [l];exact D.lw.coord.zero i
    have k : D.Z r=t := by funext i;rw [b];exact D.lz.coord.zero i
    refine ⟨q,r,?_,e,d,w,k⟩
    change D.W q=x at e;change D.Z q=z at d
    refine ⟨s.1,H.model.zeroSide r (by change ∀ i,D.W r i=0;rw [w];exact l),?_,?_,?_⟩
    · rw [e,w];exact y.finite
    · rw [←H.agree q,←H.agree r,e,d,w,k];exact y.realArea
    · rw [←H.agree q,←H.agree r,e,d,w,k];exact y.imagArea
  rintro ⟨q,r,l,rfl,rfl,rfl,rfl⟩
  exact H.project l
#print axioms complexEquivalence
end Lift

theorem Support.real (a : 0<A) {q r : Vec I K} (s : D.complexAreas A q r) :
    (∀ i,r i=0) ∧ D.equalAreas A q := by
  obtain ⟨H⟩ := D.hasLift
  obtain ⟨w,z,g⟩ := Slice.reality a (H.project s)
  exact ⟨H.model.recover _ w z,s.1,g.finite,by rw [←H.agree q];exact g.area⟩
#print axioms Support.real
end Frames39
