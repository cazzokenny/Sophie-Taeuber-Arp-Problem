import Terminals00
import Terminals01
import Terminals02
import Terminals03
import Terminals04
import Terminals05
import Terminals06
import Terminals07

open Search74 Transfer76 Window80 Poly
namespace Ledger81
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

def saved := list0 ++ list1 ++ list2 ++ list3 ++ list4 ++ list5 ++ list6 ++ list7 ++ list8 ++ list9 ++ list10 ++ list11 ++ list12 ++ list13 ++ list14 ++ list15 ++ list16 ++ list17 ++ list18 ++ list19 ++ list20 ++ list21 ++ list22

theorem counted : saved.length=92 := by decide +kernel

theorem allSeen : (List.range 42).all (fun i => (saved.map Entry.record).contains i)=true := by
  decide +kernel

theorem used : ∀i,i<42 → ∃t∈saved,t.record=i := by
  intro i h
  have p := List.all_eq_true.mp allSeen i (List.mem_range.mpr h)
  exact List.mem_map.mp (List.contains_iff_mem.mp p)

theorem confirmed : saved.all check=true := by
  simp only [saved,List.all_append,valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8,valid9,valid10,valid11,valid12,valid13,valid14,valid15,valid16,valid17,valid18,valid19,valid20,valid21,valid22]
  rfl

theorem matchesAll : ∀X∈saved.map Entry.X,Matches 9 X := every confirmed

theorem certificate {f : Selection} (q : CoveredBy saved f) : ContactOrder.Coverage :=
  Rebuild77.sufficient (finish matchesAll q)

theorem minimum {f : Selection} (q : CoveredBy saved f)
    {s : Nat} {ps : List Box} (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) :=
  ContactOrder.fromCoverage (certificate q) g

#print axioms matchesAll
#print axioms used
#print axioms minimum
end Ledger81
