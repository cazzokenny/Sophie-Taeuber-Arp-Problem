import TicketKeys
import LookupSafe
open Poly Batch79 Linear78 Search74 Rebuild77 Chart99 Case101 Check102
open Motion94 Mirror95 Pack104 Sparse97
namespace Filter106
set_option maxHeartbeats 3200000
variable {k : Nat} {D : List Disk} {V : List Witness}
variable {B : DB} {S : List Table} {A : List Input} {z : Disk} {X : Table}

/-- A missing record cannot supply a witness, even if the rest of the
    database is unconstrained. -/
theorem trimSupply {l : Actual} {a : Nat} (h : ∀i,a.testBit i=true → i∉ids l) (B : DB) :
    retain (supply l a B) (fun i => !(a.testBit i)) = localBank l := by
  funext i
  cases u : a.testBit i with
  | false => simp [retain,supply,u]
  | true =>
    have e : l.find? (fun z => z.1==i) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      have w : x.1 ≠ i := fun v => h i u (List.mem_map.mpr ⟨x,hx,v⟩)
      simp [w]
    simp [retain,u,localBank,e]

def restrictTo (B : DB) (q : List Nat) := retain B (fun i => q.contains i)

theorem justKeys {q : List Nat} (u : Required q B) : Safe (restrictTo B q) := by
  intro i e p
  unfold restrictTo retain at p
  split at p
  · exact u i (by simpa using ‹q.contains i=true›) e p
  contradiction

theorem oneTicket {p : Ticket} (u : Required (requests p) B) (c : closed A) (n : X∉S)
    (h : single B S A z X p=true) : Ruled z X := by
  apply passItem (justKeys u) c n (p:=p)
  apply (singleIff B _ X S A z p).mpr
  exact ⟨h,List.all_eq_true.mpr fun i m => by simpa using m⟩

theorem oneCatalog {ps : List (List Ticket)} (u : Required (allKeys ps) B) (c : closed A)
    (h : catalogOK B S A D ps=true) (m : z∈D) (x : X∈entire z) (n : X∉S) : Ruled z X := by
  apply passCatalog (justKeys u) c (ps:=ps) _ m x n
  apply (catalogIff B _ S A D ps).mpr
  exact ⟨h,List.all_eq_true.mpr fun i v => by simpa using v⟩

def ByDisk (B : DB) (D : List Disk) (V : List Witness) : Prop :=
  ∀z∈D, ∃p, catalogOK B (V.map Witness.X) Batch101.records [z] [p]=true ∧
    Required (diskKeys p) B

theorem perDisk (a : ByDisk B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  obtain ⟨p,h,u⟩ := a z m
  have w : Required (allKeys [p]) B := by simpa [allKeys] using u
  rcases oneCatalog w Batch101.all h (List.mem_singleton_self z) i n with r|r
  · exact Or.inl r
  exact Or.inr (Or.inr r)

theorem restrictBlocks (b : Safe B) (a : Blocks B D V) : ByDisk B D V := by
  intro z m
  obtain ⟨p,h⟩ := a z m
  exact ⟨p,h,fun j _ e u => b j e u⟩

/-- Only the missing entries actually read by these tickets need
    separate exclusion arguments. -/
theorem visited {l : Actual} {a : Nat} (v : Correct l) (q : List Nat) (B : DB) :
    Required q (supply l a B) ↔ Required (q.filter (fun i => a.testBit i)) B := by
  constructor
  · intro h i m e u
    obtain ⟨m,g⟩ := List.mem_filter.mp m
    exact h i m e (by simpa [supply,g] using u)
  · intro h i m e u
    unfold supply at u
    split at u
    · exact h i (List.mem_filter.mpr ⟨m,by assumption⟩) e u
    exact Pack104.bankSafe v i e u

#print axioms perDisk
#print axioms oneTicket
#print axioms visited
end Filter106
