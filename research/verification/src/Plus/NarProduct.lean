import Plus.NarResidue
open Poly
namespace Narrow
set_option maxHeartbeats 2200000
variable {p : Nat} {n L Z j : Int}

theorem multiple (l : 0<n) (u : -(2*n^2)<L*Z) (v : L*Z<4*n^2)
    (d : 2*n^2∣L*Z) : L*Z=0 ∨ L*Z=2*n^2 := by
  obtain ⟨c,r⟩ := d
  have t := Int.mul_pos l l
  have r1 : -1<c := Int.lt_of_mul_lt_mul_left (a:=2*n^2) (by grind) (by grind)
  have r2 : c<2 := Int.lt_of_mul_lt_mul_left (a:=2*n^2) (by grind) (by grind)
  rcases (show c=0 ∨ c=1 by omega) with y|y <;> rw [y] at r <;> grind

theorem range (l : 0<n) (a : 0<L)
    (h : (L<2*n ∧ -n<Z ∧ Z<2*n) ∨ (0<Z ∧ L+3*Z<6*n)) :
    -(2*n^2)<L*Z ∧ L*Z<4*n^2 := by
  rcases h with ⟨x,y,z⟩|⟨x,y⟩
  · have := Int.mul_lt_mul_of_pos_right x l
    have g := Int.mul_lt_mul_of_pos_left y a
    have k := Int.mul_lt_mul_of_pos_left z a
    constructor <;> grind
  have b := Int.mul_pos a x
  have c := Int.mul_pos l l
  have g := Int.mul_pos (show 0<6*n-(L+3*Z) by omega) (show 0<6*n+(L+3*Z) by omega)
  have s : 0≤(L-3*Z)*(L-3*Z) := by
    rcases Int.le_total 0 (L-3*Z) with t|t
    · exact Int.mul_nonneg t t
    have := Int.mul_nonneg (show 0≤3*Z-L by omega) (show 0≤3*Z-L by omega);grind
  constructor <;> grind

theorem factors (hp : IsPrime p) (lp : 11≤p) (l : 0<n) (w : n<p)
    (a : 0<(p:Int)*L) (b : 0<2*n^2-p*Z)
    (g : ((p:Int)*L<2*n^2 ∧ 2*n^2-p*Z<3*n^2) ∨
      (2*n^2-p*Z<2*n^2 ∧ (p:Int)*L<3*(2*n^2-p*Z)))
    (e : (p:Int)*L*(2*n^2-p*Z)=18*j*p*n^2) :
    (Z=0 ∧ L=9*j) ∨ (L*Z=2*n^2 ∧ L=p+9*j) := by
  have u := Int.mul_lt_mul_of_pos_right w l
  have t : 0<L := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have h : (L<2*n ∧ -n<Z ∧ Z<2*n) ∨ (0<Z ∧ L+3*Z<6*n) := by
    rcases g with g|g
    · left;refine ⟨?_,?_,?_⟩ <;> apply Int.lt_of_mul_lt_mul_left (a:=p) <;> grind
    right;constructor <;> apply Int.lt_of_mul_lt_mul_left (a:=p) <;> grind
  have r := range l t h
  have E : L*(2*n^2-p*Z)=18*j*n^2 := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega)
    (by grind)
  have d : 2*n^2∣L*Z := Zig.removeC (twiceUnit hp lp l w)
    (show 2*n^2∣(p:Int)*(L*Z) from ⟨L-9*j,by grind⟩)
  have t1 := Int.mul_pos l l
  rcases multiple l r.1 r.2 d with y|y
  · left
    have z : Z=0 := Int.eq_of_mul_eq_mul_left (show L≠0 by omega) (by grind)
    exact ⟨z,Int.eq_of_mul_eq_mul_left (show n^2≠0 by grind) (by grind)⟩
  right
  exact ⟨y,Int.eq_of_mul_eq_mul_left (show n^2≠0 by grind) (by grind)⟩
end Narrow
