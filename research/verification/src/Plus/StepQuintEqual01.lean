import Plus.StepQuintRigid
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q : Box}

theorem rigid14 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 7 54 0 61 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 61 0 54 7 54 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.padbce.distinct
  apply rigidity g.first g.fourth 51 0 36 51 0 36 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid15 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 68 0 75 68 0 75 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 68 0 75 68 0 75 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pabcde.distinct
  apply rigidity g.first g.second 102 0 50 102 0 50 170 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid16 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1 100 0 101 0 100 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 101 0 100 1 100 0 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 68 0 75 68 0 75 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 68 0 75 68 0 75 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply Cong.trans _ (congrFlip s c).symm
  apply rigidity g.second g.rev.third 1 100 0 101 0 100 170 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

theorem rigid17 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply rigidity g.second g.third 34 0 54 34 0 54 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid55 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 68 41 68 0 109 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 68 0 109 0 68 41 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pabcde.distinct
  apply rigidity g.first g.second 102 0 50 102 0 50 170 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

end Quint05
