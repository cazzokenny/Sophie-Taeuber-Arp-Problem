import Plus.NarInitial
import Plus.NarBox
open Poly
namespace Narrow
set_option maxHeartbeats 2000000
variable {p : Nat} {k R W L r m y i : Int}
namespace Frame

theorem fits (s : Frame p k R W L) (t : 0<m) (e : W*(2*r-W)=2*m*(L*p)) : W<r := by
  have a := s.thin
  have g := s.light
  have q := s.large
  have d := Int.mul_le_mul_of_nonneg_right (show 1≤m by omega)
    (Int.mul_nonneg (show 0≤L by omega) (show 0≤(p:Int) by omega))
  have z : W<2*r-W := Int.lt_of_mul_lt_mul_left (a:=W) (by grind) (by omega)
  omega

theorem lastTile {m r : Int} {ts : List Cell} (s : Frame p k R W L) (t : 0<m) (h : m≤k)
    (e : W*(2*r-W)=2*m*(L*p)) (z : Tree (L*p) (.trap W r) m ts) :
    ∃ v, Cell.trap W v∈ts ∧ W*(2*v-W)=2*(L*p) := by
  cases z with
  | leaf _ _ E => exact ⟨_,List.mem_cons_self,E⟩
  | triangle l b q => exact False.elim (s.noTriangle l (by omega) q)
  | turn b => exact False.elim (b.elim (s.noY h) (s.noSloping (Int.le_refl _)))
  | base b => exact False.elim (s.noBase t h (s.fits t e) e b)
  | leg l b c _ q _ p1 =>
    obtain ⟨v,y,j⟩ := lastTile s b (by omega) q p1
    exact ⟨v,List.mem_append_right _ y,j⟩
termination_by m.toNat
decreasing_by omega

theorem exactScale {ts : List Cell} (s : Frame p k R W L) (t : 0<m) (h : m≤k)
    (e : W*(2*r-W)=2*m*(L*p)) (z : Tree (L*p) (.trap W r) m ts) : k∣R := by
  obtain ⟨v,_,q⟩ := s.lastTile t h e z
  have g := s.light
  have l := s.rpos;have a := s.kpos
  rw [s.width,s.area] at q
  have D : k∣(p:Int)*R :=
    ⟨v-24*k*R,Int.eq_of_mul_eq_mul_left (show 96*R≠0 by omega) (by grind)⟩
  exact Zig.removeC (a:=p)
    (by rw [Int.natAbs_natCast]
        exact (Trap.primeUnit s.hp (show 0<k.natAbs by omega) (by omega)).symm) D

theorem initialArea (s : Frame p k R W L) :
    W*(2*((p+24*k)*R)-W)=2*k*(L*p) := by rw [s.width,s.area];grind
end Frame

theorem Small.detached (s : Small p k R W L) (l : 0<i) (d : i<k)
    (a : 0<y) (f : W*y=i*(L*p)) : BoxData p k R W L W y i := by
  have t := s.toFrame.light
  have q := s.rpos;have r := s.kpos
  refine ⟨l,d,t.2.1,a,Int.le_refl _,?_,f,s.other f s.units.2.1⟩
  rw [s.width,s.area] at f
  have g : k*y=i*(R*p) := Int.eq_of_mul_eq_mul_left (show 48*R≠0 by omega) (by grind)
  have b := Int.mul_lt_mul_of_pos_right d (show 0<R*p by omega)
  have z : y<R*p := Int.lt_of_mul_lt_mul_left (a:=k) (by grind) (by omega)
  omega
end Narrow
