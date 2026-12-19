import Plus.NarY
open Poly
namespace Narrow
set_option maxHeartbeats 2250000
variable {p : Nat} {k R W L w x y i j m b n : Int}

theorem Small.shortAxis (s : Small p k R W L) (u : w≤W) (Q : ¬(p:Int)∣w)
    (B : 0<b) (d : b≤R) (M : 0<m) (v : m≤k) (f : w*b=m*L)
    (l : 0<x) (h : x<w) (t : 0<i) (r : 0<j) (g : i+j<k)
    (a : (w-x)*y=i*(L*p)) (e : x*(x+2*y)=2*j*(L*p)) : False := by
  have P := s.large
  have H := s.toFrame.light
  have n1 := s.cannot t r g a e Q
  obtain ⟨c,z⟩ := (s.hit a e).resolve_left n1
  have b1 : 0<c := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  rw [z] at a
  have y1 : c*y=i*L := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)
  obtain ⟨q,hq⟩ := Zig.remove s.hp n1 (show (p:Int)∣x*(x+2*y) from ⟨2*j*L,by grind⟩)
  have eq : (p:Int)∣L*(2*i*b+c*m) := by
    refine ⟨(q+c)*b*c,?_⟩
    have g1 := congrArg (fun a : Int => a*b) y1
    have g2 := congrArg (fun a : Int => a*c) f
    have g3 := congrArg (fun a : Int => a*b*c) (show w+2*y=p*(q+c) by grind)
    dsimp only at g1 g2 g3;grind
  have D := Zig.remove s.hp s.units.1 eq
  have a1 := Int.mul_pos t B
  have a2 := Int.mul_pos b1 M
  have T := Int.le_of_dvd (show 0<2*i*b+c*m by grind) D
  have w1 := Int.mul_lt_mul_of_pos_right (show (p:Int)*c<W by omega) (show 0<k by omega)
  have w2 := s.toFrame.thin
  have w3 : c*k<2*R := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have w4 := Int.mul_le_mul_of_nonneg_left v (Int.le_of_lt b1)
  have w5 := Int.mul_le_mul_of_nonneg_left d (Int.le_of_lt t)
  have w6 := Int.mul_le_mul_of_nonneg_right (show i≤k-1 by omega) (Int.le_of_lt s.rpos)
  have := s.low;grind

theorem Small.noY (s : Small p k R W L) (d : GoodWidth p k R W L w) (h : n≤k) :
    ¬JunctionAt (L*p) w n := by
  rintro ⟨x,y,i,j,l,q,_,t,r,g,a,e⟩
  rcases d with ⟨b,_,z,o⟩|⟨f,u,b,m,B,z,M,v,E⟩
  · rw [o] at q a
    exact s.longAxis z l q t r (by omega) a e
  exact s.shortAxis u f B z M v E l q t r (by omega) a e
end Narrow
