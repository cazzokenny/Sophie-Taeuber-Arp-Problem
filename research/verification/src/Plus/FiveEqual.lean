import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}

theorem dimensions {x z u v : Int}
    (h : 5*(2*x*z-u^2-v^2)=6*s^2) (k : 5*x+3*z=6*s) :
    5*x=3*s ∧ z=s ∧ u=0 ∧ v=0 := by
  have w : (5*x-3*z)^2+30*u^2+30*v^2=0 := by
    have := congrArg (fun t : Int => t^2) k
    dsimp only at this;grind
  have n : ∀ a : Int, 0≤a^2 := by
    intro a;by_cases l : 0≤a
    · have := Int.mul_nonneg l l;grind
    have j : 0≤ -a := by omega
    have := Int.mul_nonneg j j;grind
  have f : ∀ a : Int, a^2=0 → a=0 := by
    intro a ha;have := Int.mul_eq_zero.mp (show a*a=0 by grind);omega
  have := n u;have := n v;have := n (5*x-3*z)
  have := f u (by omega);have := f v (by omega);have := f (5*x-3*z) (by omega)
  omega
theorem shape (g : Tile s a) (h : 5*(a.b-a.a)+3*(a.f-a.e)=6*s) :
    5*(a.b-a.a)=3*s ∧ a.f-a.e=s ∧ a.c=a.e-a.b ∧ a.d=a.f-a.a := by
  have k : a.area=2*(a.b-a.a)*(a.f-a.e)-(a.c+a.b-a.e)^2-(a.f-a.a-a.d)^2 := by
    unfold Box.area;grind
  have y := g.area
  rw [k] at y
  have := dimensions y h
  omega

namespace C35
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (_h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (_h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
  have t0 := tangent g.first 1120 672 0 1120 672 0 1344000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 321 1024 0 897 448 576 1344000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1120 448 96 1568 0 544 1344000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1247 0 1024 223 1024 0 1344000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 672 1120 0 672 1120 1344000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside

  simp only [R] at *
  have da := shape g.first (by omega)
  have de := shape g.mir.fifth (by simp only [mirror];omega)
  have m : move a ((mirror e).a-a.a) ((mirror e).c-a.c)=mirror e := by
    simp only [mirror,move,Box.mk.injEq] at *
    omega
  have f := Cong.move a ((mirror e).a-a.a) ((mirror e).c-a.c)
  rw [m] at f
  exact (List.pairwise_cons.mp g.part.unique).1 _ (by simp) (f.trans (.symm (.mirror e)))
end C35
end Five
