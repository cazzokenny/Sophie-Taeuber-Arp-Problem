import Plus.CutBudget
import Plus.CutContact
import Plus.CutReverse
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (H : Data p s k ps C D)
include H


theorem allowance (d : C.d<D.c) (e : L+R+E=s) :
    acc (-s) s (fun y => U ps s y s-L-R)=E*(2*s)+k*(D.c-C.d) := by
  have := H.g.side;have := bounds H
  have a : acc (-s) s (fun y => U ps s y s-L-R)=
      acc (-s) s (fun y => E+strip C.d D.c k y) := by
    apply accEq
    intro y i j
    rw [rowCount H i j];unfold strip;grind
  rw [a,accAdd _ _ (fun _ => E) (strip C.d D.c k),accConst (by omega),
    stripSum (by omega) (by omega) (by omega),show s- -s=2*s by omega]

omit H in
theorem noSingle (B : Bands p s k ps C D L R) (d : C.d<D.c) (e : L+R=s)
    (v : D.c-C.d=2*u) (z : (p:Int)*k*u=s^2)
    (m : q∈ps) (w : moves q) (r : inner s L R q) : False := by
  have i := B.g.side
  have t := allowance B.toData (L:=L) (R:=R) (E:=0) d (by omega)
  have a := accLe (F:=fee q) (G:=fun y => U ps s y s-L-R) (a:=-s) (b:=s)
    (fun _ lo hi => oneBound B m w r lo hi)
  have b := Int.mul_le_mul_of_nonneg_left a (show 0≤(p:Int) by omega)
  rw [t,v,costWhole B.toData m w] at b
  have := Int.mul_pos i i;grind

omit H in
theorem noDouble {q' : Box} (B : Bands p s k ps C D L R) (d : C.d<D.c) (e : L+R+k=s)
    (h : s≤2*u) (v : D.c-C.d=2*u) (z : (p:Int)*k*u=s^2)
    (m : q∈ps) (w : moves q) (r : inner s L R q) (n : q'∈ps) (f : moves q')
    (t : inner s L R q') (l : q≠q') (a : q.d<s) (b : q'.d<s) : False := by
  have i := B.g.side;have u1 := B.cap.pos;have j := B.l.lower
  have u2 := bounds B.toData
  have d1 := allowance B.toData d e
  have c := accLe (F:=fun y => fee q y+fee q' y+strip (s-1) s 1 y)
    (G:=fun y => U ps s y s-L-R) (a:=-s) (b:=s) (by
      intro y lo hi;dsimp only
      by_cases t1 : y=s-1
      · rw [rowCount B.toData lo hi];unfold fee strip;grind
      rw [show strip (s-1) s 1 y=0 by unfold strip;split <;> omega,Int.add_zero]
      exact twoBound B m w r n f t l lo hi)
  rw [accAdd _ _ (fun y => fee q y+fee q' y) (strip (s-1) s 1),
      accAdd _ _ (fee q) (fee q'),stripSum (by omega) (by omega) (by omega),d1,v] at c
  have y := Int.mul_le_mul_of_nonneg_left c (show 0≤(p:Int) by omega)
  have a1 := costWhole B.toData m w
  have a2 := costWhole B.toData n f
  have l1 : 6*s^2<(p:Int)*k*(2*s+2*u) := by grind
  have := bandLimit (p:=p) (by omega) i u1 h z (Int.le_of_lt l1)
  omega
end Cut20
