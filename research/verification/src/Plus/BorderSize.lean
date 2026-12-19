import Plus.BorderFrame
open Poly Poly.Edge Rail20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}

variable (H : Setup p m s k t ps)
include H

theorem factors : (p:Int)*k=s ∨ (p:Int)*k=2*s := by
  have r := H.unit
  rw [Int.mul_sub] at r
  rcases H.small with h|h
  · left;rw [show (p:Int)=3*(m:Int)+1 by omega] at r ⊢;grind
  right;rw [show (p:Int)=3*(m:Int)+2 by omega] at r ⊢;grind

theorem short : 0<k ∧ 2*k<s := by
  have := H.size;have := H.grid.side
  have e := factors H
  have a : 0<k := Int.pos_of_mul_pos_right (a:=(p:Int)) (by omega) (by omega)
  have b := Int.mul_le_mul_of_nonneg_right (show (5:Int)≤p by omega) (Int.le_of_lt a)
  omega

theorem cheap : (p:Int)*(2*k*(s+k))<6*s^2 := by
  have a := H.grid.side;have b := short H
  have i := Int.mul_le_mul_of_nonneg_right
    (show (p:Int)*k≤2*s by have := factors H;omega) (show 0≤s+k by omega)
  have j := Int.mul_lt_mul_of_pos_left b.2 a
  grind

theorem levels : -s<t ∧ t<0 ∧ t-k≥ -s := by
  have f := H.grid.areas (cap s k t) (by simp [tiles])
  have u := Two20.limits H.grid (q:=cap s k t) (by simp [tiles])
  rw [pinArea] at f
  have v := short H
  simp only [cap] at u
  have y : t<0 := by
    apply Classical.byContradiction
    intro h
    have a := H.grid.side;have b := H.size
    have j := Int.mul_nonneg (show 0≤s+k by omega) (show 0≤t by omega)
    have i := Int.mul_nonneg (show 0≤k by omega) (show 0≤k by omega)
    have z := Int.mul_le_mul_of_nonneg_left
      (show 2*(s+k)*(k-t)-k^2≤2*k*(s+k) by grind) (show 0≤(p:Int) by omega)
    have := cheap H;omega
  omega

theorem capFive : Poly.sides (cap s k t)=5 := by
  have := levels H;have := short H
  rw [Cut20.countBits]
  simp only [cap,Cut20.bit]
  grind

theorem tailUnique (v : q∈ps) (w : D∈ps) (a : q.has c) (b : D.has c) : q=D := by
  apply Classical.byContradiction
  intro h
  have i := HalfNet.either (List.mem_cons_of_mem (cap s k t) v)
    (List.mem_cons_of_mem _ w) h a b
  rw [show cap s k t::ps=tiles s k t ps from rfl,H.grid.cover,Box.ind] at i
  split at i <;> omega

theorem outside (v : q∈ps) (a : q.has c) : ¬(cap s k t).has c := by
  intro h
  have i := HalfNet.within v a
  have j := H.grid.cover c
  rw [tiles,mass,Box.ind,if_pos h,Box.ind] at j
  split at j <;> omega

theorem fill (a : (hex s).has c) (b : ¬(cap s k t).has c) : ∃ q∈ps,q.has c := by
  apply HalfNet.draw
  have j := H.grid.cover c
  rw [tiles,mass,Box.ind,if_neg b,Box.ind,if_pos a] at j
  omega

end Border19
