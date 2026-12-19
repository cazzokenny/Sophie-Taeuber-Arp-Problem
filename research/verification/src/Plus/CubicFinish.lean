import Plus.CubicJoint
open Poly Peel Junction
namespace Three.Grid
open Few (Before)
set_option maxHeartbeats 2600000
variable {p q r : Box} {s H : Int}
theorem Board.impossible (g : Board s H p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) (l : p.a+p.d≤H) : False := by
  have f := g.rightBox x y z
  have b := g.leftTrap x y z l

  have c := g.joined x y z
  exact g.suit.one p.a p.d c.1 l f b

theorem Board.xright (g : Board s H p q r) (x : q.b≤p.a) (y : SepY p r) (z : SepZ q r) : False := by
  rcases y with t|t
  · by_cases f : p.a+p.d≤H
    · exact g.impossible x t z f
    apply g.half.mirror.rev.impossible
    all_goals simp only [Grid.half,turn,move,Poly.mirror,SepZ] at *;omega
  exact g.wrong x t z

theorem Board.xyz (g : Board s H p q r) (x : SepX p q) (y : SepY p r) (z : SepZ q r) : False := by
  rcases x with t|t
  · apply g.half.xright
    all_goals simp only [Grid.half,turn,move,SepY,SepZ] at *;omega
  exact g.xright t y z

theorem Board.withX (g : Board s H p q r) (x : SepX p q) : False := by
  have w : SepX q p := by unfold SepX at *;omega
  rcases g.rev.axis with y|y|y
  · exact g.xx x y
  · rcases g.cycle.axis with z|z|z
    · exact g.swap.xx w z
    · exact g.cycle.cycle.yy (by unfold SepY at *;omega) (by unfold SepY at *;omega)
    exact g.xyz x y z
  rcases g.cycle.axis with z|z|z
  · exact g.swap.xx w z
  · exact g.swap.xyz w z y
  exact g.cycle.cycle.zz (by unfold SepZ at *;omega) (by unfold SepZ at *;omega)

theorem noThree (g : Board s H p q r) : False := by
  rcases g.axis with x|x|x
  · exact g.withX x
  · exact g.mirror.withX x
  rcases g.rev.axis with y|y|y
  · exact g.rev.withX y
  · exact g.rev.mirror.withX y
  exact g.zz x y
#print axioms noThree
end Three.Grid
