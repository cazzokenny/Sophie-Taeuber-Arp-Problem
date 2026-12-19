import Plus.StepSelImage
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K : Type} [Field K] [Domain K] {a b c A B : K}

def Both (a b c A B : K) (w : Four K) :=
  a*(w.x*w.x)+A*(w.t*w.t)=b*(w.y*w.y) ∧
  a*(w.x*w.x)+B*(w.t*w.t)=c*(w.z*w.z)

omit [Domain K] in
theorem Both.scale {w : Four K} (h : Both a b c A B w) (u : K) : Both a b c A B (stretch u w) := by
  unfold Both stretch at *;grind

theorem zeroLink {x y z : K} (i : a≠0) (j : b≠0) (k : c≠0)
    (e : a*(x*x)=b*(y*y)) (f : a*(x*x)=c*(z*z)) (w : x≠0 ∨ y≠0 ∨ z≠0) :
    x≠0 ∧ y≠0 ∧ z≠0 := by
  have p : a*(x*x)≠0 := by
    intro g
    have u := sqZero ((noZero g).resolve_left i)
    have v := sqZero ((noZero (e.symm.trans g)).resolve_left j)
    have t := sqZero ((noZero (f.symm.trans g)).resolve_left k)
    grind
  exact ⟨fun h => p (by grind),fun h => p (by grind),fun h => p (by grind)⟩

theorem atZero {x y z : K} (i : a≠0) (j : b≠0) (k : c≠0) (g : Same (a*b) c)
    (e : a*(x*x)=b*(y*y)) (f : a*(x*x)=c*(z*z)) (w : x≠0 ∨ y≠0 ∨ z≠0) :
    Same a 1 ∧ Same b 1 ∧ Same c 1 := by
  obtain ⟨u,v,t⟩ := zeroLink i j k e f w
  have ab := (show Same a (a*(x*x)) from ⟨x,u,rfl⟩).chain
    (show Same b (a*(x*x)) from ⟨y,v,e.symm⟩).rev
  have ac := (show Same a (a*(x*x)) from ⟨x,u,rfl⟩).chain
    (show Same c (a*(x*x)) from ⟨z,t,f.symm⟩).rev
  have r := g.rev.chain (ab.toSquare i)
  exact ⟨ac.chain r,ab.rev.chain (ac.chain r),r⟩

theorem imageIff {E : Curve K} {D : Pair K} (k : c≠0) (g : Same (D.a*D.b) c) :
    InImage E (cls D) ↔ ∃ w,Live w ∧ Both D.a D.b c E.A E.B w := by
  unfold InImage
  rw [infIff g,affineIff k g]
  constructor
  · rintro (⟨⟨x,u,h⟩,⟨y,_,l⟩,⟨z,_,r⟩⟩|⟨x,y,z,l,r⟩)
    · exact ⟨⟨0,x,y,z⟩,.inr (.inl u),by dsimp only [Both];grind⟩
    exact ⟨⟨1,x,y,z⟩,.inl (oneNZ _),by dsimp only [Both];grind⟩
  rintro ⟨w,u,h⟩
  by_cases v : w.t=0
  · left
    unfold Both at h
    exact atZero (x:=w.x) (y:=w.y) (z:=w.z) D.left D.right k g
      (by grind) (by grind) (u.resolve_left (by exact fun ne => ne v))
  obtain ⟨m,t⟩ := solveK v 1
  have e := h.scale m
  dsimp only [Both,stretch] at e
  rw [show m*w.t=1 by grind] at e
  exact .inr ⟨_,_,_,by simpa only [Semiring.mul_one] using e⟩
end Sel05
