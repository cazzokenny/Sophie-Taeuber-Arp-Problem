import StrictEntries
import TraceSafety
open Case101 Chart99 Sparse97
namespace Pack104
set_option maxHeartbeats 3000000

def localBank (l : Actual) : DB := fun i => do
  let r ← l.find? (fun z => z.1==i)
  r.2

theorem bankSafe {l : Actual} (h : Correct l) : Safe (localBank l) := by
  intro i e u
  unfold localBank at u
  cases k : l.find? (fun z => z.1==i) with
  | none => simp [k] at u
  | some r =>
    obtain ⟨t,v,b⟩ := h _ (List.mem_of_find?_eq_some k)
    have z : t=e := Option.some.inj (v.symm.trans (by simpa [k] using u))
    exact z ▸ b

def testInput (B : DB) (a : Input) (l : Tape) :=
  match decodeTrace l with
  | none => false
  | some (d,t) => accepts B a.X a.r a.k d t

theorem linked {B : DB} {a : Input} {l : Tape} (b : Safe B) (z : testInput B a l=true) :
    Case101.excludes a := by
  unfold testInput at z
  split at z
  · contradiction
  exact fun _ h => excludeTrace h b z

def strictBank := localBank StrictEntries.records
theorem strictSafe : Safe strictBank := bankSafe StrictEntries.verified.safe

theorem literal {a : Input} {l : Tape} (z : testInput strictBank a l=true) :
    Case101.excludes a := linked strictSafe z

#print axioms literal
end Pack104
