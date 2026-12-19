import Plus.StepQuintRigid
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q : Box}

theorem rigid96 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 61 150 0 211 0 150 120000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 272 0 75 272 0 75 120000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 272 0 75 272 0 75 120000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 211 0 150 61 150 0 120000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 68 0 300 68 0 300 120000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply rigidity g.second g.third 272 0 75 272 0 75 340 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid97 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 68 0 27 68 0 27 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 68 0 27 68 0 27 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pabcde.distinct
  apply rigidity g.first g.second 68 0 27 68 0 27 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid98 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 68 0 27 68 0 27 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 68 0 27 68 0 27 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 33 36 0 69 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 69 0 36 33 36 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pabcde.distinct
  apply rigidity g.first g.second 68 0 27 68 0 27 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid101 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 68 0 27 68 0 27 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 68 0 27 68 0 27 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply rigidity g.second g.third 68 0 27 68 0 27 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega

theorem rigid105 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 68 0 12 68 0 12 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 34 7 34 0 41 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 34 0 41 0 34 7 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 34 7 34 0 41 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 34 0 41 0 34 7 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply Cong.trans _ (congrFlip s c).symm
  apply rigidity g.second g.rev.third 0 34 7 34 0 41 68 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

end Quint05
