import WholeDisk
open Batch79 Linear78 Search74 Rebuild77 Chart99 Case101 Check102
namespace Filter106
set_option maxHeartbeats 2400000

/-- Visits are kept in traversal order, including multiplicities. -/
def leaves : Tree → List Nat
  | .leaf a => [a.key]
  | .cut _ => []
  | .forced _ _ q => leaves q
  | .split _ q t => leaves q ++ leaves t

def requests : Ticket → List Nat
  | .area l => match decodeTrace l with
    | none => []
    | some (_,q) => leaves q
  | _ => []

def retain (B : DB) (f : Nat → Bool) : DB :=
  fun i => if f i then B i else none

variable (B : DB) (f : Nat → Bool) (X : Table) (r k : Nat) (d : MapData)

theorem leafIff (L : List Form) (a : Leaf) :
    link (retain B f) X k d L a=true ↔ link B X k d L a=true ∧ f a.key=true := by
  cases h : f a.key <;> simp [link,retain,h]

theorem walkIff (q : Tree) (L : List Form) :
    walk (retain B f) X r k d q L=true ↔
    walk B X r k d q L=true ∧ (leaves q).all f=true := by
  induction q generalizing L with
  | leaf a => simpa [walk,leaves] using leafIff B f X k d L a
  | cut w => simp [walk,leaves]
  | forced j b t ih => simp [walk,leaves,ih,and_assoc]
  | split j lo hi il ih =>
    simp only [walk,Bool.and_eq_true,il,ih,leaves,List.all_append]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem acceptsIff (q : Tree) :
    accepts (retain B f) X r k d q=true ↔
    accepts B X r k d q=true ∧ (leaves q).all f=true := by
  simp only [Chart99.accepts,Bool.and_eq_true,walkIff,and_assoc]

variable (S : List Table) (A : List Input) (z : Disk)

/-- A failed decoding cannot become an accepted ticket even though its
    list of readable keys is empty. -/
theorem singleIff (p : Ticket) :
    single (retain B f) S A z X p=true ↔
    single B S A z X p=true ∧ (requests p).all f=true := by
  cases p with
  | linear t => simp [single,requests]
  | stored => simp [single,requests]
  | area l =>
    cases u : decodeTrace l with
    | none => simp [single,requests,u]
    | some y =>
      rcases y with ⟨a,q⟩
      simpa only [single,requests,u] using acceptsIff B f X z.r z.k a q

def diskKeys (p : List Ticket) := p.flatMap requests

theorem rowsIff (xs : List Table) (ps : List Ticket) :
    rowsOK (retain B f) S A z xs ps=true ↔
    rowsOK B S A z xs ps=true ∧ (diskKeys ps).all f=true := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp [rowsOK,diskKeys]
  | cons x xs ih =>
    cases ps with
    | nil => simp [rowsOK]
    | cons p ps =>
      have e : diskKeys (p::ps) = requests p ++ diskKeys ps := rfl
      simp only [rowsOK,Bool.and_eq_true,singleIff,ih,e,List.all_append]
      exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem diskIff (ps : List Ticket) :
    diskOK (retain B f) S A z ps=true ↔
    diskOK B S A z ps=true ∧ (diskKeys ps).all f=true :=
  rowsIff B f S A z (entire z) ps

def allKeys (ps : List (List Ticket)) := ps.flatMap diskKeys

theorem catalogIff (ds : List Disk) (ps : List (List Ticket)) :
    catalogOK (retain B f) S A ds ps=true ↔
    catalogOK B S A ds ps=true ∧ (allKeys ps).all f=true := by
  induction ds generalizing ps with
  | nil => cases ps <;> simp [catalogOK,allKeys]
  | cons y ys ih =>
    cases ps with
    | nil => simp [catalogOK]
    | cons p ps =>
      have e : allKeys (p::ps) = diskKeys p ++ allKeys ps := rfl
      simp only [catalogOK,Bool.and_eq_true,diskIff,ih,e,List.all_append]
      exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

#print axioms catalogIff
end Filter106
