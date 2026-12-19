import Plus.Work69Fan
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem nextNeighbor (a : Atlas (hex s) ps [c]) (t : v∈c.nodes) (m : p∈ps)
    (b : touch p v) :
    tot ps (fun q => tag (Follows v p q)) = 1 ∧
    tot ps (fun q => tag (Follows v q p)) = 1 := by
  have g := a.toDivision
  rw [once g.nodup _ (fun _ i _ j => singleNext g m i j),yes (leaves a t m b),
      once g.nodup _ (fun _ i _ j => singlePrev g m i j),yes (arrives a t m b)]
  exact ⟨rfl,rfl⟩

theorem incidence (a : Atlas (hex s) ps [c]) (t : v∈c.nodes) (m : p∈ps)
    (b : touch p v) (n : q∈ps) :
    tag (touch q v)=tag (p=q)+tag (Follows v p q)+tag (Follows v q p)+tag (Diagonal p q v) := by
  have key : (p=q ∨ Follows v p q ∨ Follows v q p ∨ Diagonal p q v) ↔ touch q v := by
    constructor
    · rintro (rfl|⟨_,d,_,w⟩|⟨_,d,w,_⟩|l)
      · exact b
      · exact atEnd (nxt (nxt (rev d))) w
      · exact atEnd d w
      exact l.2.2.1
    intro h
    by_cases f : p=q
    · exact .inl f
    by_cases g : beside p q v
    · rcases g with ⟨d,x|x⟩
      · exact .inr (.inl ⟨f,d,x⟩)
      exact .inr (.inr (.inl ⟨Ne.symm f,d,x⟩))
    exact .inr (.inr (.inr ⟨f,b,h,g⟩))
  have x := unpaired a.toDivision m n (v:=v)
  have y := nodeStop a t
  have z : Follows v p q → Follows v q p → False := fun i j => x i j y
  have x1 (g : Follows v p q) (r : Diagonal p q v) : False := by
    obtain ⟨_,i,w⟩ := g;exact r.2.2.2 ⟨i,.inl w⟩
  have x2 (g : Follows v q p) (r : Diagonal p q v) : False := by
    obtain ⟨_,i,w⟩ := g;exact r.2.2.2 ⟨i,.inr w⟩
  have x3 (e : p=q) (r : Follows v p q ∨ Follows v q p ∨ Diagonal p q v) : False := by
    rcases r with i|i|i
    · exact i.1 e
    · exact i.1 e.symm
    exact i.1 e
  rw [←key,tagOr x3,tagOr (fun i r => Or.elim r (z i) (x1 i)),tagOr x2]
  omega

noncomputable def diagonals (ps : List Box) (p : Box) (v : V) :=
  tot ps (fun q => tag (Diagonal p q v))

/-- Pick any one tile as the center of the fan in the dual face.
Each other incident tile is exactly one of the two neighbors or
the other endpoint of an available diagonal. -/
theorem fanCount (a : Atlas (hex s) ps [c]) (t : v∈c.nodes) (m : p∈ps)
    (b : touch p v) : diagonals ps p v = valence ps v-3 := by
  obtain ⟨f,h⟩ := nextNeighbor a t m b
  rw [valence,changeTot (fun _ n => incidence a t m b n),
    addTot,addTot,addTot,Net45.delta a.toDivision.nodup,yes m,h,f,diagonals]
  omega

#print axioms fanCount

end Dual69
