import Plus.CrownRank
open Std Lean.Grind Perim08 Boundary36 Poly.Spectrum LinearProof
namespace Cut08
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {D I J T R : Type} [DecidableEq D]
def impulse (i j : D) : Rat := if j=i then 1 else 0
def homogeneous (b : (D → Rat) → R → Rat) :=
  ∀x y t i,b (plus x t y) i=b x i+t*b y i

theorem vanishes {b : (D → Rat) → R → Rat} (l : List D) (h : homogeneous b)
    (off : ∀i∈l,∀j,b (impulse i) j=0)
    (x : D → Rat) (s : onSet l x) (j : R) : b x j=0 := by
  induction l generalizing x with
  | nil =>
    have t : plus x 1 x=x := by
      funext i;simp only [plus,s i (by simp)];grind
    have u := h x x 1 j
    rw [t] at u;grind
  | cons i l ih =>
    rw [List.forall_mem_cons] at off
    let y := plus x (-(x i)) (impulse i)
    have t : onSet l y := by
      intro k v
      unfold y plus impulse
      by_cases e : k=i
      · rw [e,if_pos rfl];grind
      rw [if_neg e,s k (by simp [e,v])];grind
    have u := ih off.2 y t
    unfold y at u;rw [h,off.1 j] at u;grind

variable [DecidableEq I] [DecidableEq J]
variable {g : Plan I J T R} {a : Table (Load I J) R}

def base (i : Coord I J) : Rat := if i=none then 1 else 0

theorem one_column (xs : List I) (ys : List J) (full : ∀i,i∈xs) (all : ∀j,j∈ys)
    (h : homogeneous a.change)
    (off : ∀i : Coord I J,i≠none → ∀j,a.change (impulse i) j=0) :
    a.smallRank := by
  let l : List (Coord I J) := xs.map (fun i => some (.inl i)) ++ ys.map (fun j => some (.inr j))
  have mem (i) : i∈l ↔ i≠none := by
    cases i with
    | none => simp [l]
    | some v => cases v <;> simp [l,full,all]
  have col (x : Load I J) (j : R) : a.change x j=x none*a.change base j := by
    have u : onSet l (plus x (-x none) base) := by
      intro i m;rw [mem] at m
      have : i=none := Classical.byContradiction m
      simp only [plus,this,base];grind
    have k := vanishes l h (fun i t => off i ((mem i).mp t)) _ u j
    rw [h] at k;grind
  intro x y i j
  rw [col x i,col y j,col y i,col x j];grind
end Cut08
