import Plus.RowRuns
import Plus.CutPentagon
open Poly Poly.Edge Shapes10
namespace Rows35
set_option maxHeartbeats 1700000

variable {p S : Nat} {q w : Box} {ps : List Box} {t : Piece}

theorem sideCount (a : Cong q w) : sides q=sides w := by
  induction a with
  | refl => rfl
  | move => rw [Cut20.countBits,Cut20.countBits];simp only [move];grind
  | mirror => rw [Cut20.countBits,Cut20.countBits];simp only [mirror];grind
  | turn => rw [Cut20.countBits,Cut20.countBits];simp only [turn];grind
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm

theorem magnitude (a : Cong q w) : (lengthDiff q).natAbs=(lengthDiff w).natAbs := by
  induction a with
  | refl => rfl
  | move => simp only [lengthDiff,J,move,Int.one_mul];omega
  | mirror => simp only [lengthDiff,J,mirror,Int.one_mul];omega
  | turn => simp only [lengthDiff,J,turn,Int.one_mul];omega
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm

theorem reading (a : Cong q (shape t)) : (lengthDiff q).natAbs=t.c := by
  rw [magnitude a]
  simp only [lengthDiff,J,shape,Frame,Int.one_mul];omega

theorem canonical (ok : q.ok) (v : sides q=5) :
    ∃ t : Piece, Cong q (shape t) ∧ (lengthDiff q).natAbs=t.c := by
  have h : Absent q := by
    unfold Box.ok at ok
    rw [Cut20.countBits] at v
    unfold Cut20.bit at v;unfold Absent;grind
  obtain ⟨b,d,c,_,_,_,t,_⟩ := normal ok h
  exact ⟨⟨b,d,c⟩,t,reading t⟩

theorem proper (z : sides (shape t)=5) : 0<t.c ∧ t.c<t.b ∧ t.c<t.h := by
  rw [Cut20.countBits] at z
  simp only [Cut20.bit,shape,Frame] at z
  grind

theorem fromGrid (g : EqualGrid S p ps) (k : q∈ps) (z : sides q=5)
    (a : Cong q (shape t)) : Fits p S t := by
  obtain ⟨u,v,w⟩ := proper ((sideCount a).symm.trans z)
  have h := Two20.limits g k
  have d := perm3 a.perm
  simp only [X,Y,Z,shape,Frame] at d
  refine ⟨u,v,w,by omega,by omega,?_⟩
  have e := g.areas q k
  rw [a.sameArea] at e
  simp only [shape,Frame,Box.area] at e
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow]
  grind

/-- The signed height drop along a common branch also forces strict
    increase of the base. This step needs no restriction on either depth. -/
theorem rising {y : Piece} (hp : IsPrime p) (a : Fits p S t) (b : Fits p S y)
    (eq : y.h+t.c=t.h) :
    2*y.b*y.h+t.c^2=2*t.b*y.h+2*t.b*t.c+y.c^2 ∧ t.b<y.b := by
  have pp := Nat.lt_trans Nat.zero_lt_one hp.1
  have e := a.area
  have k := b.area
  rw [←eq] at e
  have j : 2*y.b*y.h+t.c^2=2*t.b*y.h+2*t.b*t.c+y.c^2 := by
    apply Nat.eq_of_mul_eq_mul_left pp;grind
  refine ⟨j,?_⟩
  by_cases g : y.b≤t.b
  · have r := Nat.mul_le_mul_right y.h (Nat.mul_le_mul_left 2 g)
    have u := Nat.mul_lt_mul_of_pos_right a.base a.pos
    rw [←Nat.pow_two] at u
    rw [Nat.mul_assoc 2 t.b t.c] at j
    omega
  omega
end Rows35
