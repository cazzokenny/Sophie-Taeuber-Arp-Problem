import Plus.NarUnits
open Poly
namespace Narrow
set_option maxHeartbeats 2400000
variable {p : Nat} {k R W L x y i j m b c w : Int}

theorem Small.hit (s : Small p k R W L)
    (a : (w-x)*y=i*(L*p)) (e : x*(x+2*y)=2*j*(L*p)) :
    (p:Int)∣x ∨ (p:Int)∣w-x := by
  by_cases h : (p:Int)∣x
  · exact .inl h
  right
  by_cases q : (p:Int)∣w-x
  · exact q
  have d := s.other a q
  have t := Zig.remove s.hp h (show (p:Int)∣x*(x+2*y) from ⟨2*j*L,by grind⟩)
  exact False.elim (h (by rw [show x=x+2*y-2*y by grind]
                          exact Int.dvd_sub t (Int.dvd_mul_of_dvd_right d)))

theorem Small.longAxis (s : Small p k R W L) (d : b≤R) (l : 0<x) (h : x<p*b)
    (t : 0<i) (u : 0<j) (g : i+j<k) (a : (p*b-x)*y=i*(L*p)) (e : x*(x+2*y)=2*j*(L*p)) :
    False := by
  have P := s.large
  have H := s.toFrame.light
  have q : (p:Int)∣x := by
    rcases s.hit a e with q|q
    · exact q
    rw [show x=p*b-(p*b-x) by grind];exact Int.dvd_sub (Int.dvd_mul_right _ _) q
  obtain ⟨c,z⟩ := q
  rw [z] at l h a e
  have b1 : 0<c := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have b2 : c<b := Int.lt_of_mul_lt_mul_left (a:=p) h (by omega)
  have r : (b-c)*y=i*L := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)
  have v : c*(p*c+2*y)=2*j*L := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)
  have E : 2*L*(j*(b-c)-c*i)=p*(c^2*(b-c)) := by
    have e1 := congrArg (fun t : Int => t*(b-c)) v
    have e2 := congrArg (fun t : Int => 2*c*t) r
    dsimp only at e1 e2;grind
  have U := prod s.hp (tiny P (by decide : (0:Int)<2) (by decide)) s.units.1
  have D := Zig.remove s.hp U (show (p:Int)∣2*L*(j*(b-c)-c*i) from ⟨_,E⟩)
  have y1 := Int.mul_pos b1 b1
  have z1 := Int.mul_pos (show 0<(p:Int) by omega)
    (Int.mul_pos (show 0<c^2 by grind) (show 0<b-c by omega))
  have l1 : 0<j*(b-c)-c*i := Int.lt_of_mul_lt_mul_left (a:=2*L) (by grind) (by omega)
  have M := Int.le_of_dvd l1 D
  have z2 := Int.mul_pos b1 t
  have z3 := Int.mul_lt_mul_of_pos_left (show b-c<R by omega) u
  have z4 := Int.mul_lt_mul_of_pos_right (show j<2*k by omega) s.rpos
  have := s.low;grind

theorem Small.cannot (s : Small p k R W L) (r : 0<i) (u : 0<j)
    (g : i+j<k) (a : (w-x)*y=i*(L*p)) (e : x*(x+2*y)=2*j*(L*p))
    (q : ¬ (p:Int)∣w) : ¬(p:Int)∣x := by
  intro t
  have d : ¬(p:Int)∣w-x := fun z => q (by rw [show w=w-x+x by grind];exact Int.dvd_add z t)
  have z := s.other a d
  have l := s.toFrame.light
  have y1 := s.one (m:=2*j) (by omega) (by omega) e (Int.dvd_add t (Int.dvd_mul_of_dvd_right z))
  exact y1 t
end Narrow
