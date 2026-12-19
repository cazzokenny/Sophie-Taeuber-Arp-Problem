import Poly.Cycle
import Poly.Reality
import Poly.Supports
import Poly.Layouts
import Poly.Geometry
import Poly.Nine4788
import Poly.Side
import Poly.Candidates
import Poly.Count12
import Poly.Count14
import Poly.Count16
import Poly.Count18
import Poly.Count24
import Poly.Count27
import Poly.Count48
import Poly.Count75
import Poly.Prime73
import Poly.Gap11
import Poly.Gap13
import Poly.Gap17
import Poly.Gap79
import Poly.Gap139
import Poly.Local
import Poly.Range
import Poly.Tail
import Poly.Frame

namespace Poly
/-- Descriptive statement independent of the sufficient spectrum test. -/
structure Dissection (s : Int) (k : Nat) (ps : List Box) : Prop where
  side : 0 < s
  nontrivial : 2 ≤ k
  count : ps.length = k
  valid : ∀ p ∈ ps, p.ok
  covers : Covers (hex s) ps
  areas : ∀ p ∈ ps, cellsInColumns p (p.b-p.a).toNat * (k : Int) = 6*s*s
  separate : ps.Pairwise (fun a b => ¬ Cong a b)
theorem Perfect.dissection {s k ps} (h : Perfect s k ps) : Dissection s k ps :=
  ⟨h.side,h.nontrivial,h.count,h.valid,h.covers,h.equalCounts,h.noRepetition⟩
def Attainable (k : Nat) := ∃ (s : Int) (ps : List Box), Dissection s k ps
def IsPrime (p : Nat) := 1 < p ∧ ∀ d : Nat, 1 < d → d < p → p % d ≠ 0
theorem prime_example : IsPrime 73 ∧ Attainable 73 :=
  ⟨⟨prime73.1,fun d a b => prime73.2 d (List.mem_range.mpr b) a⟩,_,_,certPrime73.dissection⟩
theorem exists_prime : ∃ p, IsPrime p ∧ Attainable p := ⟨73,prime_example⟩
theorem examples : ∀ n ∈ ([9,12,14,16,18,24,27,48,73,75] : List Nat), Attainable n := by
  intro n hn
  simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,certSide111.dissection⟩
  · exact ⟨_,_,certCount12.dissection⟩
  · exact ⟨_,_,certCount14.dissection⟩
  · exact ⟨_,_,certCount16.dissection⟩
  · exact ⟨_,_,certCount18.dissection⟩
  · exact ⟨_,_,certCount24.dissection⟩
  · exact ⟨_,_,certCount27.dissection⟩
  · exact ⟨_,_,certCount48.dissection⟩
  · exact ⟨_,_,certPrime73.dissection⟩
  · exact ⟨_,_,certCount75.dissection⟩
theorem layouts504 : layouts.length = 12 ∧ (layouts.map layoutKey).Nodup ∧
    ∀ ps ∈ layouts, Dissection 504 9 ps :=
  ⟨twelve.1,twelve.2.1,fun ps h => (twelve.2.2 ps h).dissection⟩
#print axioms prime_example
#print axioms exists_prime
#print axioms examples
#print axioms layouts504
end Poly
