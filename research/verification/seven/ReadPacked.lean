import CheckRefinement
import KeySet
open Sparse97 Pack104
namespace Close105
set_option maxHeartbeats 3000000

theorem saved {r : Nat × List Int} {a : Plan}
    (h : (parseEntry r.2).any (fun e => L105.check e a)=true) : Correct [raw r] := by
  intro z g
  obtain rfl := List.mem_singleton.mp g
  cases v : parseEntry r.2 with
  | none => rw [v] at h;contradiction
  | some e =>
    rw [v] at h
    exact ⟨e,v,L105.excludes (a:=a) h⟩

#print axioms saved
end Close105
