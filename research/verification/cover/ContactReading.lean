import SupportRigidity
import ChangeOrder

open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85 Balance93
namespace Motion94
set_option maxHeartbeats 2600000
variable {s t : Int} {k r i : Nat} {ps ys rs qs : List Box} {c : Graph} {f : V → Box}
variable {p q : Box} {v w : V} {vs xs : List V} {M : V → Word} {d : D}
variable {D0 : V → Box → D} {X : Table}

theorem reflects (z : 0≤t) (l : t<6) (q : Box) : orientedAt t (orientedAt t q)=q := by
  have a : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [orientedAt,Trident.backwards,Poly.turns,Poly.turn]

theorem reflectsCong (t : Int) (q : Box) : Cong q (orientedAt t q) := by
  unfold orientedAt
  induction t.toNat with
  | zero => simpa [Poly.turns,Poly.oriented,Poly.turn,mirror,Trident.backwards] using orientation q 9
  | succ n ih => exact .trans ih (.turn _)

def pullBack (ys qs : List Box) (t : Int) (p : Box) :=
  orientedAt t (atId qs (pos ys p))

variable (G : Geometry s k ps c f r ys vs M D0)
include G

theorem oneContact (j : vs⊆xs) (z : 0≤t) (l : t<6)
    (i : Contacts (xs.map (block ys M D0 t)) qs)
    (m : p∈ps) (n : q∈ps) (a : Flanks p q v d)
    (b : w∈c.nodes) (y : Follows w p q) :
    H (pullBack ys qs t p) d + H (pullBack ys qs t q) (rev d)=0 := by
  have e := G.chart.sites.subset b
  have ar := (G.chart.side w b p m q n).mpr y
  have f0 := ((flipSign w p q _).mp (G.labels w e p m q n ar)).2
  have rd0 := (uniqueLine G.raw.input.placed.toDivision m n y.1 a f0).1
  have e0 : (pos ys p,pos ys q)∈edges (M w) := (edgeIff _).mpr ar
  have u0 := i _ (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (j e),List.mem_map_of_mem e0⟩)
  simp only [datum,readPos (G.chart.tiles.subset m)] at u0
  have u1 := (matchesAxis z l (pullBack ys qs t p) (D0 w p)).1
  have u2 := (matchesAxis z l (pullBack ys qs t q) (D0 w p)).2
  unfold pullBack at *
  rw [reflects z l,rd0] at u1 u2
  rw [←u1,←u2]
  exact u0

/-- Every seam contributes a contact in at least one of the two orders.
The exterior face can occur at at most one end. -/
theorem captured (j : vs⊆xs) (z : 0≤t) (l : t<6)
    (i : Contacts (xs.map (block ys M D0 t)) qs) : Carries ps (pullBack ys qs t) := by
  intro p m q n y v d a
  obtain ⟨h,u,e,b,t0⟩ := Face70.bothFaces G.raw.input.placed m n ⟨y,v,d,a⟩
  cases h with
  | some w => exact Int.le_of_eq (oneContact G j z l i m n a e.1 e.2)
  | none =>
    cases u with
    | none => exact (t0 rfl).elim
    | some w =>
      have k0 := oneContact G j z l i n m a.flip b.1 b.2
      rw [flipDir,Int.add_comm] at k0
      exact Int.le_of_eq k0

#print axioms captured
end Motion94
