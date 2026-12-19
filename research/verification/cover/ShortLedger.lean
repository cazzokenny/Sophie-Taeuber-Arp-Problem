import Stabilizer9

open Search74 Transfer76 Ledger81 Motion94
namespace Short96
set_option maxHeartbeats 170000000
set_option maxRecDepth 32768

def echoes := Stabilizer9.cases.map Witness.X
def initial := saved.map Entry.X
def remaining := initial.filter fun t => decide (t∉echoes)

theorem counts : initial.length=92 ∧ echoes.length=20 ∧ remaining.length=72 := by
  refine ⟨by rw [initial,List.length_map,counted],by rw [echoes,List.length_map,Stabilizer9.count],?_⟩
  decide +kernel

theorem distinct : initial.Nodup := by decide +kernel

theorem accounts : echoes.Nodup ∧ echoes⊆initial := by
  have p : echoes.Nodup ∧ echoes.all (fun x => decide (x∈initial))=true := by decide +kernel
  exact ⟨p.1,fun _ h => of_decide_eq_true (List.all_eq_true.mp p.2 _ h)⟩

theorem separation {X : Table} (h : X∈initial) : Moves 9 X ∨ X∈remaining := by
  by_cases j : X∈echoes
  · exact .inl (Stabilizer9.excluded j)
  exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true j⟩)

theorem transfer {X : Table} (h : X∈remaining) : Matches 9 X :=
  Ledger81.matchesAll X (List.mem_filter.mp h).1

theorem separates : remaining.Nodup ∧ ∀X∈remaining,X∉echoes :=
  ⟨distinct.filter _,fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩

#print axioms counts
#print axioms distinct
#print axioms accounts
#print axioms separation
#print axioms transfer
end Short96
