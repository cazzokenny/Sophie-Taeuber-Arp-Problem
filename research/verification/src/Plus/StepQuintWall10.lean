import Plus.StepQuintBound
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 8000000
variable {s : Int} {a b c d e p q : Box}

theorem wall120 (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 1 1 1 0 2 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 1 0 1 0 1 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 1 0 1 1 0 840168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 0 2 0 1 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 0 3 0 1 2 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall121 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 5 b c) (h3 : R 2 a d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 12 9 26 0 21 18291753 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 14 0 19 14 0 19 13702726 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 12 0 19 0 12 7 10493695 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 8 1 8 0 9 5313689 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 8 0 27 0 8 19 11396593 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall122 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 3 0 1 3 0 1 1455213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 1 0 3 0 1 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 1 0 2 0 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 0 1 0 1 0 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 0 3 0 1 2 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall123 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 3 0 1 3 0 1 1455213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 1 0 3 0 1 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 1 0 2 0 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 0 2 0 1 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 2 0 1 1 1 0 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall124 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 17 13 0 30 0 13 14684926 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 17 0 3 17 0 3 6000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 19 11 14 17 13 12 20665401 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 3 0 14 3 0 14 5444911 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 11 0 25 0 11 14 12304948 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall125 (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 1 0 1 0 1 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 3 0 1 3 0 1 1455213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 1 0 3 0 1 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 3 0 1 2 1 0 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 0 2 0 1 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall126 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h3 : R 2 a d) (h4 : R 1 b d) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 174 53 145 227 0 198 175314507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 32 143 0 175 0 143 102212581 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 5 63 0 15 53 10 25134929 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 143 0 288 0 143 145 147830188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 84 0 350 21 63 287 139111888 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall127 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 25 0 4 25 0 4 8401680 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 25 0 11 25 0 11 13932610 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 4 0 17 4 0 17 6928203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 8 17 0 25 0 17 14071247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 17 0 29 0 17 12 15684387 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall128 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 4 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h7 : R 2 b e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1 1 1 2 0 2 1571810 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 3 0 2 1 2 0 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 2 0 1 1 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 2 0 1 2 0 1 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 0 2 1 0 2 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall129 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 2 b d) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 24 0 4 24 0 4 8231932 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 24 0 17 24 0 17 16970562 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 11 13 0 24 0 13 12672341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 4 0 17 4 0 17 6928203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 13 0 30 0 13 17 14684926 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall130 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 2 a d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 19 0 19 19 0 19 15963192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 19 0 3 19 0 3 6343129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 5 15 4 1 19 0 7836565 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 19 0 19 0 19 11287681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 34 0 15 19 15 0 16750768 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall131 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 2 0 1 2 0 1 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 2 0 2 0 2 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 1 0 2 1 0 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 2 0 2 1 1 1 1571810 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 0 1 0 1 0 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Quint05
