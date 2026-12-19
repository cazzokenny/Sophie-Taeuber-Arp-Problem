import Plus.PassTape
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

def U (ps : List Box) (s y x : Int) :=
  sum (fun j => agg (visit (above j (j+y))) ps) (-s) (x+s).toNat
def V (ps : List Box) (s y x : Int) :=
  sum (fun j => agg (visit (below j (j+y))) ps) (-s) (x+s).toNat

omit H in
theorem next (a : -s≤x) (ps : List Box) (y : Int) :
    U ps s y (x+1)=U ps s y x+agg (visit (above x (x+y))) ps ∧
    V ps s y (x+1)=V ps s y x+agg (visit (below x (x+y))) ps := by
  unfold U V
  simp only [show (x+1+s).toNat=(x+s).toNat+1 by omega,sum,
    show -s+((x+s).toNat:Int)=x by omega,and_self]

omit H in
theorem firstRow (ps : List Box) (s y : Int) : U ps s y (-s)=0 ∧ V ps s y (-s)=0 := by
  simp only [U,V,show -s+s=0 by omega,Int.toNat_zero,sum,and_self]

theorem bits (c : Cell) : 0≤agg (visit c) ps ∧ agg (visit c) ps≤(hex s).ind c ∧
    agg (visit c) ps≤1 := by
  have a := dominated (f:=visit c) (c:=c) ps (by intro t;simp only [visit,Box.ind];grind)
  rw [H.g.cover] at a
  unfold Box.ind at a ⊢;split <;> grind

theorem rows (y : Int) : Tape s (U ps s y) ∧ Tape s (V ps s y) := by
  obtain ⟨a,b⟩ := firstRow ps s y
  refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩
  · intro x u _;rw [(next u ps y).1];have := bits H (above x (x+y));omega
  intro x u _;rw [(next u ps y).2];have := bits H (below x (x+y));omega

theorem gateZero (a : x= -s ∨ x=s) (z : Int) : Q ps x z=0 := by
  have f (L : List Box) (v : ∀ q∈L,q∈ps) : Q L x z=0 := by
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.forall_mem_cons] at v
      have := limits H.g v.1
      have b : vert x z q=0 := by
        simp only [vert,Box.ind,Box.has,above,alongZ];grind
      change vert x z q+Q L x z=0;rw [b,ih v.2];omega
  exact f ps (fun _ m => m)

theorem slide (a : -s≤x) (_b : x≤s) (y : Int) :
    V ps s (y+1) x=U ps s y x+Q ps x (x+y) := by
  have d := span (f:=fun j => V ps s (y+1) j-U ps s y j-Q ps j (j+y)) a (by
    intro j u _
    dsimp only
    rw [(next u ps (y+1)).2,(next u ps y).1,←Int.add_assoc,show j+1+y=j+y+1 by omega,
      ←(pieces ps H.g.ok j (j+y+1)).1,←(pieces ps H.g.ok j (j+y)).2]
    omega)
  dsimp only at d
  rw [(firstRow ps s (y+1)).2,(firstRow ps s y).1,gateZero H (.inl rfl)] at d
  omega

theorem stepP (a : -s≤x) (y : Int) :
    U ps s y (x+1)=U ps s y x+P ps x (x+y+1)+Q ps x (x+y) := by
  rw [(next a ps y).1,←(pieces ps H.g.ok x (x+y)).2];omega

theorem stepQ (a : -s≤x) (y : Int) :
    V ps s (y+1) (x+1)=V ps s (y+1) x+P ps x (x+y+1)+Q ps (x+1) (x+y+1) := by
  rw [(next a ps (y+1)).2,←Int.add_assoc,←(pieces ps H.g.ok x (x+y+1)).1];omega
end Path20
