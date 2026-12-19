import UnaryBank
import MinimumCheck
open Sparse97 Chart99 Poly Check102
namespace Unary103
set_option maxHeartbeats 4000000

/-- A row is reusable only when the complete entry agrees. -/
def Other (B : DB) := ∀i e,B i=some e → (i,some e)∉records → e.accept=true

theorem checked {B : DB} (h : Other B) : Checked B := by
  intro i e g
  by_cases q : (i,some e)∈records
  · obtain ⟨u,r,a,_⟩ := result q
    have : e=u := Option.some.inj r
    exact this.symm ▸ a
  exact h i e g q

theorem seven {B : DB} (h : Other B) (s : Seven B) : ¬Attainable 7 :=
  Check102.seven (checked h) s

theorem eight {B : DB} (h : Other B) (t : Eight B) : ¬Attainable 8 :=
  Check102.eight (checked h) t

theorem minimum {B : DB} (h : Other B) (s : Seven B) (t : Eight B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  Check102.minimum (checked h) s t

theorem pointwise {B : DB} (h : Other B)
    (s : Left B Mirror95.basis7 Stabilizer7.cases)
    (t : Left B Mirror95.basis8 Stabilizer8.cases) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 :=
  Check102.reduced (checked h) s t

#print axioms minimum
#print axioms pointwise
end Unary103
