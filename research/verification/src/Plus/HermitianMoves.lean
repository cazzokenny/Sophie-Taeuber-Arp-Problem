import Plus.Hermitian
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {h k l : H K}
theorem GL.refl (h : H K) : GL h h := by
  refine ⟨E,F,lE,lF,by simp only [E,F,D,N];grind,?_⟩
  intro z;have r : mix E F z=z := by cases z;simp only [mix,E,F,Col.mk.injEq];grind
  rw [r]
theorem GL.trans (a : GL h k) (b : GL k l) : GL h l := by
  obtain ⟨x,y,u,v,d,f⟩ := a
  obtain ⟨z,w,i,j,e,g⟩ := b
  refine ⟨_,_,u.mixed v i,u.mixed v j,by rw [dMix,d,e];grind,?_⟩
  intro m
  have t : mix x y (mix z w m)=mix (mix x y z) (mix x y w) m := by
    simp only [mix,Col.mk.injEq];grind
  rw [g,f,t]
theorem GL.conj (a : GL h k) : GL h.conj k.conj := by
  obtain ⟨x,y,u,v,d,f⟩ := a
  refine ⟨_,_,u.barred,v.barred,?_,?_⟩
  · rw [←d];simp only [bar,D,N];grind
  intro z
  have t : mix x y (bar z)=bar (mix (bar x) (bar y) z) := by
    simp only [bar,mix,Col.mk.injEq];grind
  rw [qBar,qBar,f,t]
def rot (a b : K) (x : Col K) :=
  Col.mk (a*x.a-b*x.b) (b*x.a+a*x.b) (a*x.c-b*x.d) (b*x.c+a*x.d)
theorem qRot (a b : K) (x : Col K) : h.Q (rot a b x)=N a b*h.Q x := by
  simp only [rot,H.Q,N];grind
theorem GL.symm (a : GL h k) : GL k h := by
  obtain ⟨x,y,u,v,d,f⟩ := a
  let z := Col.mk y.c y.d (-x.c) (-x.d)
  let w := Col.mk (-y.a) (-y.b) x.a x.b
  have iz : L z := ⟨v.2.2.1,v.2.2.2,u.2.2.1.neg,u.2.2.2.neg⟩
  have iw : L w := ⟨v.1.neg,v.2.1.neg,u.1,u.2.1⟩
  refine ⟨z,w,iz,iw,by rw [←d];simp only [D,N,z,w];grind,?_⟩
  let r := x.a*y.c-x.b*y.d-x.c*y.a+x.d*y.b
  let i := x.a*y.d+x.b*y.c-x.c*y.b-x.d*y.a
  intro m
  have t : mix x y (mix z w m)=rot r i m := by
    simp only [rot,mix,z,w,r,i,Col.mk.injEq];grind
  change N r i=1 at d
  rw [f,t,qRot,d];grind
theorem Rel.refl (h : H K) : Rel h h := .inl (GL.refl _)
theorem Rel.trans (a : Rel h k) (b : Rel k l) : Rel h l := by
  rcases a with p|p <;> rcases b with q|q
  · exact .inl (p.trans q)
  · exact .inr (p.conj.trans q)
  · exact .inr (p.trans q)
  · have := p.conj.trans q;rw [twice] at this;exact .inl this
theorem Rel.symm (a : Rel h k) : Rel k h := by
  rcases a with p|p
  · exact .inl p.symm
  have := p.symm.conj;rw [twice] at this;exact .inr this
theorem Rel.bar (h : H K) : Rel h h.conj := .inr (GL.refl _)
end Shape24
