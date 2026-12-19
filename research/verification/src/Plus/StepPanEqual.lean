import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 25000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem dimensions {x z u v : Int}
    (h : 10*(2*x*z-u^2-v^2)=6*s^2) (k : 10*x+3*z=6*s) :
    10*x=3*s ∧ z=s ∧ u=0 ∧ v=0 := by
  have w : (10*x-3*z)^2+60*u^2+60*v^2=0 := by
    have := congrArg (fun t : Int => t^2) k
    dsimp only at this;grind
  have n : ∀ a : Int, 0≤a^2 := by
    intro a;by_cases l : 0≤a
    · have := Int.mul_nonneg l l;grind
    have j : 0≤ -a := by omega
    have := Int.mul_nonneg j j;grind
  have f : ∀ a : Int, a^2=0 → a=0 := by
    intro a ha;have := Int.mul_eq_zero.mp (show a*a=0 by grind);omega
  have := n u;have := n v;have := n (10*x-3*z)
  have := f u (by omega);have := f v (by omega);have := f (10*x-3*z) (by omega)
  omega

theorem requiredOf (g : Table s a b c d e)
    (h : 10*(a.b-a.a)+3*(a.d-a.c)=6*s) : False := by
  have y := g.first.area
  unfold Box.area at y
  have m := dimensions y h
  apply g.bad
  refine ⟨a.b-a.a,by norm_cast;omega,a,by simp,?_⟩
  have x : move a (-a.a) (-a.c)=tile (a.b-a.a) s 0 := by
    simp only [move,tile,Box.mk.injEq];omega
  exact x ▸ Cong.move a (-a.a) (-a.c)
theorem rigid115 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 20 0 6 20 0 6 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 8 0 15 8 0 15 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 12 4 12 0 16 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 12 10 0 12 10 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 8 11 8 0 19 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply requiredOf g
  simp only [R] at *
  omega

theorem rigid116 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 20 0 6 20 0 6 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 8 11 8 0 19 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 12 4 12 0 16 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 12 10 0 12 10 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 8 15 0 8 15 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply requiredOf g
  simp only [R] at *
  omega

theorem wall385 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 13846 17113 13846 0 30959 19984067333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 13868 18546 0 18568 13846 4700 19999513834 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 19465 17106 0 19465 17106 19989045700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 18568 919 16228 19487 0 17147 20011635870 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 13868 17140 13868 0 31008 20015740765 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega
theorem wall386 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 2 a c) (h2 : R 1 b c) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1 13868588 17144482 13868568 21 31013049 20018151410191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 13846005 18568519 0 18545936 13868588 4699931 19999776677345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 19487444 16225557 918925 18568519 17144482 20010394937817 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 19464861 0 17107542 19464861 0 17107542 19989875249685 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 28 13845977 17107542 13846005 0 30953519 19981802900619 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
