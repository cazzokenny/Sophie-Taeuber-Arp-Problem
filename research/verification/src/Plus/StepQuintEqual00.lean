import Plus.StepQuintRigid
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q : Box}

theorem rigid1 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 7 54 0 61 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 61 0 54 7 54 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 51 0 36 51 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply Cong.trans _ (congrFlip s c).symm
  apply rigidity g.second g.rev.third 7 54 0 61 0 54 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

theorem rigid10 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 2 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 1 100 0 101 0 100 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 68 0 75 68 0 75 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 101 0 100 1 100 0 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 68 0 75 68 0 75 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.padbce.distinct
  apply Cong.trans _ (congrFlip s d).symm
  apply rigidity g.first g.rev.fourth 1 100 0 101 0 100 170 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

theorem rigid11 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 2 b e) (h8 : R 1 c e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 1 100 0 101 0 100 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 102 0 50 102 0 50 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 68 41 68 0 109 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 101 0 100 1 100 0 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 68 0 109 0 68 41 60000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.padbce.distinct
  apply Cong.trans _ (congrFlip s d).symm
  apply rigidity g.first g.rev.fourth 1 100 0 101 0 100 170 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

theorem rigid12 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 33 36 0 69 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 7 54 0 61 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 61 0 54 7 54 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 69 0 36 33 36 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.pbcade.distinct
  apply Cong.trans _ (congrFlip s c).symm
  apply rigidity g.second g.rev.third 7 54 0 61 0 54 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

theorem rigid13 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have y0 := g.first.inside
  have z0 := tangent g.first 33 36 0 69 0 36 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 34 0 54 34 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 7 54 0 61 0 54 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 69 0 36 33 36 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 61 0 54 7 54 0 36000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply g.padbce.distinct
  apply Cong.trans _ (congrFlip s d).symm
  apply rigidity g.first g.rev.fourth 33 36 0 69 0 36 102 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,flipBox,Arm05.half,turn,move] at *;omega

end Quint05
