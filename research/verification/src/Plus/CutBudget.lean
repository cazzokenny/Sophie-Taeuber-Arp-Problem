import Plus.CutRuns
import Plus.CutSum
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (B : Bands p s k ps C D L R)
include B


omit B in
theorem charge (f : Filled s y L R F) (a : firstX s y+L≤x) (b : x≤z)
    (c : z≤lastX s y-R) : L≤F x ∧ F z≤F s-R := by
  have := f.ends;have := f.gates
  have := f.slope (by omega) a (by omega)
  have := f.slope (by omega) c (by omega)
  omega

theorem spare (a : -s≤y) (b : y<s) : 0≤U ps s y s-L-R := by
  have f := occupiedU B a b
  have := f.ends;have := f.gates
  have := f.slope (a:=firstX s y+L) (b:=lastX s y-R) (by omega) (by omega) (by omega)
  omega

theorem spend (m : q∈ps) (v : moves q) (r : inner s L R q) (a : q.c≤y) (b : y<q.d) :
    L≤U ps s y (leftAt q y) ∧ U ps s y (rightAt q y)≤U ps s y s-R ∧
    U ps s y (rightAt q y)-U ps s y (leftAt q y)=fee q y := by
  have := limits B.g m
  have d := (contained B.toData m v a (by omega)).2.1
  have t := inside v a (by omega) r
  have h := charge (occupiedU B (y:=y) (by omega) (by omega)) t.1 (by omega) t.2
  refine ⟨h.1,h.2,?_⟩
  rw [runU B.toData m v a b _ _ (by omega) (by omega) (by omega),lengthAt,fee,strip,if_pos ⟨a,b⟩]

theorem oneBound (m : q∈ps) (v : moves q) (r : inner s L R q) (a : -s≤y) (b : y<s) :
    fee q y≤U ps s y s-L-R := by
  by_cases h : q.c≤y ∧ y<q.d
  · have := spend B m v r h.1 h.2;omega
  rw [fee,strip,if_neg h];exact spare B a b

theorem twoBound {q' : Box} (m : q∈ps) (v : moves q) (r : inner s L R q)
    (n : q'∈ps) (w : moves q') (t : inner s L R q') (d : q≠q') (a : -s≤y) (b : y<s) :
    fee q y+fee q' y≤U ps s y s-L-R := by
  by_cases h : q.c≤y ∧ y<q.d
  case neg => rw [fee,strip,if_neg h,Int.zero_add];exact oneBound B n w t a b
  by_cases j : q'.c≤y ∧ y<q'.d
  case neg => rw [show fee q' y=0 by rw [fee,strip,if_neg j],Int.add_zero];exact oneBound B m v r a b
  have c := contained B.toData m v h.1 (by omega)
  have e := contained B.toData n w j.1 (by omega)
  have z := spend B m v r h.1 h.2
  have x := spend B n w t j.1 j.2
  have f := occupiedU B a b
  have := f.ends
  by_cases i : rightAt q y≤leftAt q' y
  · have := f.slope (by omega) i (by omega);omega
  by_cases u : rightAt q' y≤leftAt q y
  · have := f.slope (by omega) u (by omega);omega
  let X := max (leftAt q y) (leftAt q' y)
  exact (exclusivity B.toData (c:=above X (X+y)) m n d
    ((sliceU v).mpr ⟨h.1,h.2,by unfold X;omega,by unfold X;omega⟩)
    ((sliceU w).mpr ⟨j.1,j.2,by unfold X;omega,by unfold X;omega⟩)).elim
end Cut20
