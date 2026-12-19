import TwoMethods
import ExactDomain
open Poly Search74 Batch79 Motion94 Mirror95 Chart99 Case101 Check102 Pack104
namespace Close105
set_option maxHeartbeats 90000000
set_option maxRecDepth 131072
variable {B : DB}

def eightDB (B : DB) := supply LatestRows.records Remaining8.mask B

theorem ready8 (h : Required Remaining8.keys B) : Safe (eightDB B) :=
  supplement LatestRows.verified.safe Remaining8.verified h

theorem installed8 : Installed closed8 eightDB :=
  installKeys LatestRows.verified accounting8 (by decide +kernel) (by decide +kernel)

theorem exactRequired (B : DB) :
    Required request8 (eightDB B) ↔ Required Remaining8.keys B := by
  constructor
  · intro g i m e u
    apply g i
    · rw [←demand8.2.2 i,split8.2.2 i]
      exact List.mem_append_right _ m
    simp [eightDB,supply,(Remaining8.verified.2.2 i).mpr m,u]
  · exact fun h i _ e u => ready8 h i e u

theorem exactBank (B : DB) :
    (Required request7 sevenDB ∧ Required request8 (eightDB B)) ↔
    Required Remaining8.keys B :=
  ⟨fun g => (exactRequired B).mp g.2,fun h => ⟨total7,(exactRequired B).mpr h⟩⟩

theorem eight (h : Required Remaining8.keys B) (s : Eight (eightDB B)) :
    ¬Attainable 8 := Checks96.eight (passOrder (ready8 h) s)

/-- Only the eight-tile arithmetic remainder needs an outside table.
    Both geometric catalogs still need their complete matching witnesses. -/
theorem minimum (h : Required Remaining8.keys B)
    (s : Seven sevenDB) (t : Eight (eightDB B)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  Checks96.minimum (passOrder safe7 s) (passOrder (ready8 h) t)

theorem original (h : Original Remaining8.keys B)
    (s : Seven sevenDB) (t : Eight (eightDB B)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := minimum (oldRule h) s t
  exact ⟨u.1,u.2.1⟩

theorem pointwise (h : Required Remaining8.keys B)
    (s : Rest sevenDB basis7 Stabilizer7.cases)
    (t : Rest (eightDB B) basis8 Stabilizer8.cases) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := Checks96.minimum (restOk safe7 s) (restOk (ready8 h) t)
  exact ⟨u.1,u.2.1⟩

theorem sameTable (h : Outside LatestRows.records B) (s : Seven B) (t : Eight B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := both (ready LatestRows.verified.safe h) s t
  exact ⟨u.1,u.2.1⟩

#print axioms minimum
#print axioms pointwise
#print axioms installed8
end Close105
