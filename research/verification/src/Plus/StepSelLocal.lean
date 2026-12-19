import Plus.StepSelPrimitive
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

open Frac
variable {q : Nat} {d e f i j : Int} {R : Type} [CommRing R] [Domain R]

def embed (w : Four R) : Four (Frac R) := ⟨incl w.t,incl w.x,incl w.y,incl w.z⟩

theorem embedSol {w : Four R} : Fits d e f i j (embed w) ↔ Fits d e f i j w := by
  have e (a : Int) : (a:Frac R)=incl (a:R) := rfl
  have p (x y : R) : incl x=incl y ↔ x=y := ⟨inj,congrArg incl⟩
  simp only [Fits,embed,e,←incM,←incA,p]

theorem embedLive {w : Four R} : Live (embed w) ↔ Live w := by
  have c (x : R) : incl x≠0 ↔ x≠0 := ⟨fun h t => h (t ▸ incZ),nonzero⟩
  simp only [Live,embed,c]

theorem clear (w : Four (Frac R)) :
    ∃ (a : Frac R) (v : Four R),a≠0 ∧ embed v=stretch a w := by
  obtain ⟨u,t,k,A⟩ := denom w.t
  obtain ⟨b,x,l,B⟩ := denom w.x
  obtain ⟨c,y,m,C⟩ := denom w.y
  obtain ⟨r,z,n,D⟩ := denom w.z
  refine ⟨incl (t*x*y*z),⟨u*x*y*z,t*b*y*z,t*x*c*z,t*x*y*r⟩,
    nonzero (Domain.prod (Domain.prod (Domain.prod k l) m) n),?_⟩
  simp only [embed,stretch,Four.mk.injEq,incM]
  rw [←A,←B,←C,←D];grind

theorem fracIff : HasPoint (Frac R) d e f i j ↔ HasPoint R d e f i j := by
  constructor
  · rintro ⟨w,u,k⟩
    obtain ⟨a,v,h,l⟩ := clear w
    refine ⟨v,embedLive.mp ?_,embedSol.mp ?_⟩
    · rw [l]
      exact u.imp (Domain.prod h) (Or.imp (Domain.prod h) (Or.imp (Domain.prod h) (Domain.prod h)))
    rw [l]
    unfold Fits stretch at *
    constructor <;> grind
  rintro ⟨w,u,k⟩;exact ⟨embed w,embedLive.mpr u,embedSol.mpr k⟩

theorem localPoint (q : Nat) [Place q] :
    HasPoint (Qp q) d e f i j ↔ Projective q d e f i j :=
  fracIff.trans (integralIff q)
#print axioms localPoint
end Sel05
