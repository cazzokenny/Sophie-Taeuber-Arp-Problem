import KeySet
import SavedTables
open Sparse97 Pack104
namespace Close105
set_option maxHeartbeats 2000000

/- The geometric matcher reads only ordered equations and the projection.
   A newly checked system needs no reduction instructions in the live table. -/
def trim (e : Entry) : Entry := {e with steps:=[],factors:=[]}
def strip (r : Nat × Option Entry) := (r.1,r.2.map trim)
def compact (l : Actual) : Actual := l.map strip

theorem agreesTrim (e : Entry) : Agrees e (trim e) := ⟨rfl,rfl,rfl⟩

theorem sameKeys (l : Actual) : ids (compact l) = ids l := by
  simp [ids,compact,List.map_map,Function.comp_def,strip]

variable {l : Actual} {n b : Nat}

theorem compactOk (h : Correct l) : Correct (compact l) := by
  intro r m
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,v,t⟩ := h a u
  exact ⟨trim e,by simp [strip,v],reuse (agreesTrim e) t⟩

theorem compactCertified (h : Certified l n b) : Certified (compact l) n b :=
  ⟨compactOk h.safe,by rw [sameKeys];exact h.count⟩

theorem compactLookup (i : Nat) (l : Actual) :
    localBank (compact l) i=(localBank l i).map trim := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1=i
    · simp [localBank,compact,strip,h]
    simpa [localBank,compact,strip,h] using ih

#print axioms compactCertified
#print axioms compactLookup
end Close105
