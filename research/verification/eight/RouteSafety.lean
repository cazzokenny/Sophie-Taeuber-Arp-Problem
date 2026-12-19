import MaskedSafety
open Poly Batch79 Linear78 Search74 Rebuild77 Chart99 Case101 Check102
open Motion94 Mirror95 Pack104 Sparse97
namespace Filter106
set_option maxHeartbeats 3200000
variable {k : Nat} {D : List Disk} {V : List Witness}
variable {B : DB} {S : List Table} {A : List Input} {z : Disk} {X : Table}
variable {a m n : Nat} {l : Actual}

/-- Erasing every index outside a certified list is equivalent to using the
    local list, provided the external and internal domains are disjoint. -/
theorem trimBank (u : Certified l n m) (dis : ∀i,a.testBit i=true → i∉ids l) (B : DB) :
    retain (supply l a B) (fun i => m.testBit i) = localBank l := by
  have miss : ∀ i, m.testBit i=false → localBank l i=none := by
    intro i h
    have e : l.find? (fun z => z.1==i) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      have w : x.1 ≠ i := by
        intro p
        have v := (u.count.2.2 i).mpr (List.mem_map.mpr ⟨x,hx,p⟩)
        simp [h] at v
      simp [w]
    simp [localBank,e]
  funext i
  cases hm : m.testBit i with
  | false => simp [retain,hm,miss i hm]
  | true =>
    have h : a.testBit i=false := by
      cases ha : a.testBit i with
      | false => rfl
      | true => exact False.elim (dis i ha ((u.count.2.2 i).mp hm))
    simp [retain,hm,h,supply]

theorem surviving (u : Certified l n m) (dis : ∀i,a.testBit i=true → i∉ids l)
    {p : Ticket} (h : single (supply l a B) S A z X p=true) :
    single (localBank l) S A z X p=true ↔ ∀i∈requests p,i∈ids l := by
  rw [←trimBank u dis B,singleIff,and_iff_right h,List.all_eq_true]
  exact ⟨fun t i v => (u.count.2.2 i).mp (t i v),fun t i v => (u.count.2.2 i).mpr (t i v)⟩

theorem survivesDisk (dis : ∀i,a.testBit i=true → i∉ids l)
    {ps : List Ticket} (h : diskOK (supply l a B) S A z ps=true) :
    diskOK (localBank l) S A z ps=true ↔ ∀i∈diskKeys ps,a.testBit i=false := by
  rw [←trimSupply dis B,diskIff,and_iff_right h,List.all_eq_true]
  simp only [Bool.not_eq_true']

theorem localResult (u : Certified l n m) (dis : ∀i,a.testBit i=true → i∉ids l)
    {p : Ticket} (c : Case101.closed A) (w : X∉S)
    (h : single (supply l a B) S A z X p=true) (v : ∀i∈requests p,i∈ids l) :
    Ruled z X :=
  passItem (Pack104.bankSafe u.safe) c w ((surviving u dis h).mpr v)

def Pending (l : Actual) (a : Nat) (B : DB) (D : List Disk) (V : List Witness) : Prop :=
  ∀z∈D, ∃p, catalogOK (supply l a B) (V.map Witness.X) Batch101.records [z] [p]=true ∧
    Required ((diskKeys p).filter (fun i => a.testBit i)) B

theorem pendingIff (v : Correct l) :
    ByDisk (supply l a B) D V ↔ Pending l a B D V := by
  simp only [ByDisk,Pending,visited v]

theorem passPending (v : Correct l) (s : Pending l a B D V) :
    Checks96.SmallTask k D V :=
  perDisk ((pendingIff v).mpr s)

theorem pendingOfBlocks {q : List Nat} (u : Counts q n a)
    (p : Required q B) (s : Blocks (supply l a B) D V) : Pending l a B D V := by
  intro z m
  obtain ⟨ps,h⟩ := s z m
  refine ⟨ps,h,?_⟩
  intro i t
  exact p i ((u.2.2 i).mp (List.mem_filter.mp t).2)

#print axioms localResult
#print axioms passPending
end Filter106
