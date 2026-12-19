import IntervalSound
open Search74 Transfer76 Window80

namespace Ledger81
set_option maxHeartbeats 2000000

structure Entry where
  disk : Nat
  serial : Nat
  record : Nat
  π : List Nat
  symm : Nat
  X : Table

def detects (π : List Nat) (j : Nat) (e : Pick) (a : ContactOrder.Dart) : Bool :=
  decide ((π[a.1]?=some e.a ∧ π[a.2.1]?=some e.b ∧ pull j a.2.2=axis e.d) ∨
    (π[a.1]?=some e.b ∧ π[a.2.1]?=some e.a ∧ pull j a.2.2=ContactOrder.opp (axis e.d)))

def check (t : Entry) : Bool :=
  match ContactOrder.records[t.record]? with
  | none => false
  | some w => t.π.isPerm (List.range 9) && decide (t.symm<12) &&
    (w.flatMap ContactOrder.darts).all fun a => t.X.flatten.any fun e => detects t.π t.symm e a

theorem matched {t : Entry} (ok : check t=true) : Matches 9 t.X := by
  unfold check at ok
  cases m : ContactOrder.records[t.record]? with
  | none => simp [m] at ok
  | some w =>
    simp only [m,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
    refine ⟨w,List.mem_of_getElem? m,t.π,List.isPerm_iff.mp ok.1.1,t.symm,ok.1.2,?_⟩
    intro a h
    obtain ⟨e,z,y⟩ := ok.2 a h
    simp only [detects,decide_eq_true_eq] at y
    exact ⟨e,z,y⟩

theorem every {L : List Entry} (ok : L.all check=true) :
    ∀X∈L.map Entry.X,Matches 9 X := by
  intro X h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
  exact matched (List.all_eq_true.mp ok _ m)

/-- A sufficient remaining input. This asserts inclusion of the geometrically
possible residual tables, without requiring a particular order of search. -/
def CoveredBy (L : List Entry) (f : Selection) :=
  ∀s : Nat,Target s → ∀r,4≤r → r≤9 → ∀ws∈Polygon72.candidates r 9,
    let plan := f r ws
    plan.1.Perm ws ∧ ∀X∈fast r 9 plan.2.1 plan.1,Left s r X (plan.2.2 X) → X∈L.map Entry.X

theorem finish {L : List Entry} {f : Selection} (p : ∀X∈L.map Entry.X,Matches 9 X)
    (a : CoveredBy L f) : Rebuild77.FinalCheck := by
  apply Window80.sufficient (f:=f)
  intro s b r c d ws e
  obtain ⟨u,v⟩ := a s b r c d ws e
  exact ⟨u,fun _ i z => p _ (v _ i z)⟩

#print axioms every
#print axioms finish
end Ledger81
