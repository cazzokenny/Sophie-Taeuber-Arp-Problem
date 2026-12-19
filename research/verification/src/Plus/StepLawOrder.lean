import Plus.StepLawSupport
open Poly Gaps05 Curve05
namespace Local05
set_option maxHeartbeats 1100000
variable {p : Nat} {i j : Int}

/-- Squareclass representatives with the right real signs and primitive
solutions of the two quadrics at every prime and every precision. -/
def Everywhere (p : Nat) (i j : Int) (t : Ticket) :=
  Admissible t ∧ RealTest p i j t ∧ ∀ q, IsPrime q → At q p i j t
def Coverings (p : Nat) (i j : Int) := { t : Ticket // Everywhere p i j t }

theorem listedIff (k : Parameters p i j) (t : Ticket) :
    t∈winners (p%24) i j ↔ Everywhere p i j t := by
  rw [winners,List.mem_filter]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨(deckIff _).mp u,atInfinity k u,(allPrimes k u).mp v⟩
  rintro ⟨a,_,b⟩
  have g := (deckIff _).mpr a
  exact ⟨g,(allPrimes k g).mpr b⟩

theorem subtypeOrder {α : Type} {P : α → Prop} {l : List α} (d : l.Nodup)
    (u : ∀ x,x∈l ↔ P x) : Order {x // P x} l.length := by
  have g := fun a => (u a).mp
  let L := l.attachWith P g
  have e : L.map (fun x => x.val)=l := by
    simpa only [List.map_id,id_eq] using List.attachWith_map_val (f:=id) g
  refine ⟨L,?_,List.length_attachWith,fun x => (List.mem_attachWith g _).mpr ((u _).mpr x.property)⟩
  have h : (L.map (fun x => x.val)).Nodup := e.symm ▸ d
  exact List.Pairwise.imp (fun ne t => ne (congrArg Subtype.val t)) (List.pairwise_map.mp h)

theorem coveringOrder (k : Parameters p i j) : Order (Coverings p i j) (size (p%24) i j) := by
  rw [←sameTable k]
  exact subtypeOrder (distinct (p:=p) (i:=i) (j:=j)) (listedIff k)

theorem exactCount (k : Parameters p i j) (n : Nat) :
    Order (Coverings p i j) n ↔ n=size (p%24) i j :=
  ⟨fun g => g.unique (coveringOrder k),fun e => e.symm ▸ coveringOrder k⟩
#print axioms coveringOrder
end Local05
