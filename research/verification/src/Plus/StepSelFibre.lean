import Plus.StepSelCurve
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R : Type} [Field K] [Domain K] [CommRing R] {E : Curve K}
namespace FinitePt
variable (v : FinitePt E) (i : Hom K R)

abbrev Over := Half (i.f E.A) (i.f E.B) (i.f v.X) (i.f v.Y)

def Graph (g : Hom v.tags.B R) (h : v.Over i) :=
  v.tags.Point i g ∧ ∃ w : Roots (i.f E.A) (i.f E.B) (i.f v.X) (i.f v.Y),
    w.half (E.extend i)=h ∧ w.α v.mode=g.f v.tags.X ∧ w.β v.mode=g.f v.tags.Y

theorem forward (g : Hom v.tags.B R) (p : v.tags.Point i g) :
    ∃ h,v.Graph i g h ∧ ∀ z,v.Graph i g z → z=h := by
  obtain ⟨a,b⟩ := v.tags.eval i g p
  rw [(v.extendTags i).1] at a
  rw [(v.extendTags i).2] at b
  obtain ⟨w,u,r⟩ := Roots.recordsExist (E.extend i) (v.extendMode i)
    (v.extendOn i) (v.extendZero i) a b
  refine ⟨_,⟨p,w,rfl,u,r⟩,?_⟩
  rintro _ ⟨_,z,rfl,t,k⟩
  rw [Roots.recordsUnique (E.extend i) (v.extendMode i) (t.trans u.symm) (k.trans r.symm)]

theorem backward (h : v.Over i) :
    ∃ g,v.Graph i g h ∧ ∀ l,v.Graph i l h → ∀ z,l.f z=g.f z := by
  obtain ⟨w,rfl⟩ := h.recover (E.extend i)
  obtain ⟨a,b⟩ := w.squares v.mode
  rw [←(v.extendTags i).1] at a
  rw [←(v.extendTags i).2] at b
  obtain ⟨g,l,u,r,t⟩ := v.tags.universal i a b
  refine ⟨g,⟨l,w,rfl,u.symm,r.symm⟩,?_⟩
  rintro f ⟨p,z,e,m,n⟩
  have d := Roots.unique (E.extend i) e
  rw [d] at m n
  exact t f p m.symm n.symm

theorem action {g : Hom v.tags.B R} {h : v.Over i} (e : v.Graph i g h) :
    (∃ l,v.Graph i (g.after v.tags.P) l ∧ Chord (i.f E.A) h l) ∧
    (∃ l,v.Graph i (g.after v.tags.Q) l ∧ Chord 0 h l) := by
  obtain ⟨p,w,rfl,u,r⟩ := e
  obtain ⟨a,b,c,d⟩ := v.tags.automorphisms i g p
  obtain ⟨j,k⟩ := w.signs v.mode
  rw [u,r] at j k
  exact ⟨⟨_,⟨a,w.P,rfl,congrArg Prod.fst (j.trans c.symm),
    congrArg Prod.snd (j.trans c.symm)⟩,w.shiftP _⟩,
    ⟨_,⟨b,w.Q,rfl,congrArg Prod.fst (k.trans d.symm),
      congrArg Prod.snd (k.trans d.symm)⟩,w.shiftQ _⟩⟩
#print axioms forward
#print axioms backward
#print axioms action
end FinitePt
end Sel05
