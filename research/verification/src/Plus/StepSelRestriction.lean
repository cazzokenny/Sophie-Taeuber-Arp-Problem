import Plus.StepSelScalars
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K L R : Type} [Field K] [Field L] [Domain K] [Domain L] [CommRing R]

namespace Pair
variable (D : Pair K) (f : Hom K L)
omit [Domain K] in
def extend : Pair L := ⟨f.f D.a,f.f D.b,f.nz D.left,f.nz D.right⟩

omit [Domain K] in
theorem baseMap :
    ∃ h : Hom D.B (D.extend f).B, D.Point ((D.extend f).k.after f) h ∧
      h.f D.X=(D.extend f).X ∧ h.f D.Y=(D.extend f).Y := by
  obtain ⟨h,t,a,b,_⟩ := D.universal ((D.extend f).k.after f)
    (D.extend f).XX (D.extend f).YY
  exact ⟨h,t,a,b⟩

omit [Domain K] in
theorem baseChange {h : Hom D.B (D.extend f).B}
    (u : h.f D.X=(D.extend f).X) (v : h.f D.Y=(D.extend f).Y)
    (l : D.Point ((D.extend f).k.after f) h)
    (i : Hom L R) (g : Hom D.B R) (p : D.Point (i.after f) g) :
    ∃ q : Hom (D.extend f).B R,(D.extend f).Point i q ∧ (∀ z,q.f (h.f z)=g.f z) ∧
      ∀ r : Hom (D.extend f).B R,(D.extend f).Point i r →
        (∀ z,r.f (h.f z)=g.f z) → ∀ z,r.f z=q.f z := by
  obtain ⟨a,b⟩ := D.eval (i.after f) g p
  obtain ⟨q,w,x,y,s⟩ := (D.extend f).universal i a b
  refine ⟨q,w,D.onBasis (g:=q.after h) (h:=g) ?_ ?_ ?_,?_⟩
  · intro z;dsimp only [Hom.after];rw [l,p];exact w _
  · dsimp only [Hom.after];rw [u,x]
  · dsimp only [Hom.after];rw [v,y]
  intro r t k
  exact s r t (u ▸ k D.X) (v ▸ k D.Y)

omit [Domain K] in
theorem respect {h : Hom D.B (D.extend f).B}
    (u : h.f D.X=(D.extend f).X) (v : h.f D.Y=(D.extend f).Y)
    (l : D.Point ((D.extend f).k.after f) h) (z : D.B) :
    h.f (D.P.f z)=(D.extend f).P.f (h.f z) ∧ h.f (D.Q.f z)=(D.extend f).Q.f (h.f z) := by
  obtain ⟨a,b,c,d⟩ := D.facts
  obtain ⟨r,s,t,w⟩ := (D.extend f).facts
  constructor
  · refine D.onBasis (g:=h.after D.P) (h:=(D.extend f).P.after h) ?_ ?_ ?_ z
    · intro e;dsimp only [Hom.after];rw [D.pk,l];exact ((D.extend f).pk _).symm
    · dsimp only [Hom.after];rw [a,h.neg,u,r]
    dsimp only [Hom.after];rw [b,v,s]
  refine D.onBasis (g:=h.after D.Q) (h:=(D.extend f).Q.after h) ?_ ?_ ?_ z
  · intro e;dsimp only [Hom.after];rw [D.qk,l];exact ((D.extend f).qk _).symm
  · dsimp only [Hom.after];rw [c,u,t]
  dsimp only [Hom.after];rw [d,h.neg,v,w]
end Pair

def restrict (f : Hom K L) : H1 K → H1 L :=
  Quotient.lift (fun D : Pair K => cls (D.extend f)) (by
    intro D E w
    have h := Pair.isoIff.mp (show D.model.Iso E.model from w)
    exact eqClass.mpr ⟨h.1.map f,h.2.map f⟩)

theorem restrictClass (f : Hom K L) (D : Pair K) :
    restrict f (cls D)=cls (D.extend f) := rfl
end Sel05
