import Plus.StepSelFibre
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K : Type} [Field K] [Domain K]

def trivialPair (K : Type) [Field K] [Domain K] : Pair K := ⟨1,1,oneNZ _,oneNZ _⟩

namespace Curve
variable (E : Curve K)

def two : Bool → Bool → Option K
  | false,false => none
  | true,false => some (-E.A)
  | false,true => some 0
  | true,true => some (-E.B)

def kernel : Option K → Prop
  | none => True
  | some x => On E.A E.B x 0

theorem kernelIff (z : Option K) : E.kernel z ↔ ∃ i j,E.two i j=z := by
  constructor
  · cases z with
    | none => exact fun _ => ⟨false,false,rfl⟩
    | some x =>
      intro h
      change 0*0=x*(x+E.A)*(x+E.B) at h
      rcases noZero (show x*(x+E.A)*(x+E.B)=0 by grind) with p|p
      · rcases noZero p with t|t
        · exact ⟨false,true,by simp [two,t]⟩
        exact ⟨true,false,by simp [two];grind⟩
      exact ⟨true,true,by simp [two];grind⟩
  rintro ⟨i,j,rfl⟩
  cases i <;> cases j <;> simp only [two,kernel,On] <;> grind

theorem kernelUnique (i j u v : Bool) (h : E.two i j=E.two u v) : i=u ∧ j=v := by
  have a := unitNZ E.smooth.1
  have b := unitNZ E.smooth.2.1
  have c := unitNZ E.smooth.2.2
  cases i <;> cases j <;> cases u <;> cases v <;> simp [two] at * <;> grind

/-- Identity, vertical line, or horizontal line through distinct roots. -/
def sumZero (x y z : Option K) : Prop :=
  (x=none ∧ y=z) ∨ (y=none ∧ x=z) ∨
  (x=y ∧ z=none) ∨ ∃ a b c,x=some a ∧ y=some b ∧ z=some c ∧ a≠b ∧ c= -E.A-E.B-a-b

theorem zeroAction (i j : Bool) :
    E.sumZero (some (-E.A)) (E.two i j) (E.two (!i) j) ∧
    E.sumZero (some 0) (E.two i j) (E.two i (!j)) := by
  have a := unitNZ E.smooth.1
  have b := unitNZ E.smooth.2.1
  have c := unitNZ E.smooth.2.2
  cases i <;> cases j <;> simp [sumZero,two] <;> grind

def signBit (K : Type) [Field K] (i : Bool) : K := if i then -1 else 1

theorem signUnique {x : K} (h : x*x=1) :
    ∃ i,signBit K i=x ∧ ∀ j,signBit K j=x → j=i := by
  have a : (1:K)≠ -1 := fun e => oneNZ K (opposite e)
  rcases choiceSq (y:=1) (show x*x=1*1 by grind) with e|e
  · exact ⟨false,by simp [signBit,e],by intro j;cases j <;> simp [signBit,e] <;> grind⟩
  exact ⟨true,by simp [signBit,e],by intro j;cases j <;> simp [signBit,e] <;> grind⟩

theorem signsAtInfinity (i j : Bool) :
    (∃ g : Hom (trivialPair K).B K,(trivialPair K).Point (Hom.ident _) g ∧
       g.f (trivialPair K).X=signBit K i ∧ g.f (trivialPair K).Y=signBit K j) ∧
    signBit K (!i)= -signBit K i ∧ signBit K (!j)= -signBit K j := by
  have u (z : Bool) : signBit K z*signBit K z=1 ∧ signBit K (!z)= -signBit K z := by
    cases z <;> simp [signBit] <;> grind
  obtain ⟨g,w,t,r,_⟩ := (trivialPair K).universal (Hom.ident _) (u i).1 (u j).1
  exact ⟨⟨g,w,t,r⟩,(u i).2,(u j).2⟩
end Curve

def InImage (E : Curve K) (u : H1 K) :=
  u=cls (trivialPair K) ∨ ∃ v : FinitePt E,u=cls v.tags
end Sel05
