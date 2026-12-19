import Plus.Step68Orbit
namespace Trace68
open Poly
set_option maxHeartbeats 1300000
variable {p m L j R n q k d b u v F k₄ k₅ k₆ D : Nat} {a : Int} {r s : Rat} {x y : Nat → Rat}

theorem powerCut (h : D^j≤25*L^4) (t : p<4*D) (z : 25*L^4*4^(R+1)≤p^(R+1)) :
    j≤R := by
  apply Classical.byContradiction;intro rev
  have w := Nat.pow_le_pow_right (show 0<D by omega) (show R+1≤j by omega)
  have y := Nat.pow_lt_pow_left t (show R+1≠0 by omega)
  rw [Nat.mul_comm 4 D,Nat.mul_pow] at y
  have := Nat.mul_le_mul_right (4^(R+1)) (Nat.le_trans w h)
  omega

theorem pathLength (hp : IsPrime p) (b : 3<p) (d : 0<D) (f : 0<m) (ne : s≠0)
    (o : Orbit (3*p*m^2) r s x y) (e : 2*D*r=a) (c : D.Coprime a.natAbs)
    (g : slot (3*p*m^2) u (x 0) (y 0)) (l : slot (3*p*m^2) v (x j) (y j))
    (scale : L=p*m) (h : u^2≤2*L^2) (w : v^2≤2*L^2)
    (z : 25*L^4*4^(R+1)≤p^(R+1)) : j≤R := by
  have i : 0<3*p*m^2 := Nat.mul_pos (by omega) (Nat.pow_pos f)
  have a1 := Nat.mul_le_mul_right (m^2) (show p≤p*p by have t := Nat.mul_le_mul_left p (show 1≤p by omega);omega)
  have a2 : 3*p*m^2≤3*L^2 := by rw [scale,Nat.mul_pow,Nat.pow_two p];grind
  exact powerCut (distance o e c g l i a2 h w) (denominator hp b d f ne o.unit e) z

theorem cutoff {C : Nat} (l : L≤p^C) (g : 25*4^(4*C+1)≤p) :
    25*L^4*4^(4*C+1)≤p^(4*C+1) := by
  have t := Nat.pow_le_pow_left l 4
  rw [←Nat.pow_mul,Nat.mul_comm C 4] at t
  rw [show 25*L^4*4^(4*C+1)=L^4*(25*4^(4*C+1)) by grind,Nat.pow_succ p]
  exact Nat.mul_le_mul t g

theorem budgets (e : k=k₄+k₅+k₆) (z : F=2*q+2*k₄+k₅)
    (l : b≤6+3*F+k₄+3*k₅+6*k₆) (h : 2*n≤24+13*F+3*(k₄+3*k₅+6*k₆)) :
    b≤6+6*q+7*k ∧ 2*n≤24+26*q+29*k := by omega

theorem asymmetric (e : k=k₄+k₅+k₆) (z : F=2*q+2*k₄+k₅)
    (l : b≤6+3*F+k₄+3*k₅+6*k₆) (h : 2*n≤24+13*F+3*(k₄+3*k₅+6*k₆))
    (c : 3*p+n≤3*(q+k+b+d)+R*n) (r : 1≤R) :
    6*p≤24*R+12+(26*R+16)*q+(29*R+19)*k+6*d := by
  obtain ⟨i,t⟩ := budgets e z l h
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le r
  have y := Nat.mul_le_mul_left w t
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at y c ⊢
  grind

theorem limited {Q : Nat} (e : k=k₄+k₅+k₆) (z : F=2*q+2*k₄+k₅)
    (l : b≤6+3*F+k₄+3*k₅+6*k₆) (h : 2*n≤24+13*F+3*(k₄+3*k₅+6*k₆))
    (c : 3*p+n≤3*(q+k+b+d)+R*n) (r : 1≤R) (a : q≤Q+d) (j : d≤1) :
    6*p≤(29*R+19)*k+(26*R+16)*Q+50*R+34 := by
  have x := asymmetric e z l h c r
  have y := Nat.mul_le_mul_left (26*R+16) (show q≤Q+1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at y
  omega
end Trace68
