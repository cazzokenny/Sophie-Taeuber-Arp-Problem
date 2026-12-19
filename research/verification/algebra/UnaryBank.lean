import UnaryRows0
import UnaryRows1
import UnaryRows2
import UnaryRows3
import Elim00
import Elim01
import Elim02
import Elim03
import Elim04
import Elim05
import Elim06
import Elim07
import Elim08
open Sparse97 Chart99
namespace Unary103
set_option maxHeartbeats 200000000
set_option maxRecDepth 131072

def exceptions : Cases := [unpackOne Elim00.record,unpackOne Elim01.record,unpackOne Elim02.record,unpackOne Elim03.record,unpackOne Elim04.record,unpackOne Elim05.record,unpackOne Elim06.record,unpackOne Elim07.record,unpackOne Elim08.record]

theorem allExtra : Valid exceptions := by
  unfold exceptions
  apply append (one Elim00.verified)
  apply append (one Elim01.verified)
  apply append (one Elim02.verified)
  apply append (one Elim03.verified)
  apply append (one Elim04.verified)
  apply append (one Elim05.verified)
  apply append (one Elim06.verified)
  apply append (one Elim07.verified)
  exact one Elim08.verified

def records : Cases := UnaryRows0.records ++ (UnaryRows1.records ++
  (UnaryRows2.records ++ (UnaryRows3.records ++ exceptions)))

theorem size : records.length=1005 := by
  simp only [records,List.length_append,UnaryRows0.count,UnaryRows1.count,UnaryRows2.count,UnaryRows3.count]
  decide +kernel

theorem verified : Valid records :=
  append UnaryRows0.verified (append UnaryRows1.verified
    (append UnaryRows2.verified (append UnaryRows3.verified allExtra)))

theorem result {q : Nat × Option Entry} (h : q∈records) :
    ∃e,q.2=some e ∧ e.accept=true ∧ ∀x,¬Solution e x := by
  have u := verified q h
  cases z : q.2 with
  | none => rw [z] at u;contradiction
  | some e =>
    rw [z] at u
    exact ⟨e,rfl,u,rejectEntry u⟩

def separate : Nat → List Nat → Bool
 | 0,l => decide l.Nodup
 | n+1,l =>
   let p := fun a : Nat => a.testBit n
   separate n (l.filter p) && separate n (l.filter fun a => !p a)

theorem uniqueKeys {n : Nat} {l : List Nat} (h : separate n l=true) : l.Nodup := by
  induction n generalizing l with
  | zero => exact of_decide_eq_true h
  | succ n ih =>
    let p := fun a : Nat => a.testBit n
    apply (List.filter_append_perm p l).nodup_iff.mp
    simp only [separate,Bool.and_eq_true] at h
    refine List.nodup_append.mpr ⟨ih h.1,ih h.2,?_⟩
    intro a x b y e
    subst b
    have a1 := (List.mem_filter.mp x).2
    have a2 := (List.mem_filter.mp y).2
    simp [a1] at a2

def keys := records.map Prod.fst
theorem distinct : keys.Nodup :=
  uniqueKeys (n:=8) (by decide +kernel)

#print axioms result
#print axioms distinct
end Unary103
