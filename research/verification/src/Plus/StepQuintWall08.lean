import Plus.StepQuintBound
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 8000000
variable {s : Int} {a b c d e p q : Box}

theorem wall96 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 5 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 22 0 4 22 0 4 7881474 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 10 0 30 10 0 30 14552137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 4 0 19 4 0 19 7324415 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 12 19 13 0 31 15285517 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 12 0 31 0 12 19 14552137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall97 (g : Table s a b c d e) (h2 : R 0 b c) (h4 : R 3 b d) (h5 : R 1 c d) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have x1 := g.second.ok
  have y2 := g.third.inside
  have z2 := tangent g.third 1 4 0 5 0 4 2910427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 5 0 4 1 4 0 2910427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R,Box.ok] at *
  omega

theorem wall98 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 5 b d) (h7 : R 2 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 19 14 0 33 0 14 16029384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 19 0 20 19 0 20 16377890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 19 0 3 19 0 3 6343129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 14 0 20 0 14 6 11334486 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 4 0 20 4 0 20 7514691 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall99 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h4 : R 2 b d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 2 1 0 3 0 1 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 0 1 2 0 1 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 0 1 0 1 0 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 1 0 1 0 1 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 3 0 2 2 1 1 1970368 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall100 (g : Table s a b c d e) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 12 0 12 12 0 12 10082016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1 16 0 17 0 16 10082016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 16 0 16 0 16 0 9505416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 16 6 6 22 0 12 13177520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 18 0 22 12 6 16 16334733 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall101 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h6 : R 0 a e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 17 0 12 17 0 12 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 9 0 16 9 0 16 10082016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 10 0 16 10 0 16 10627378 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 10 7 6 17 0 13 11777346 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 15 0 23 8 7 16 15041120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall102 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h4 : R 0 b d) (h5 : R 4 c d) (h8 : R 2 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 21 0 3 21 0 3 6668627 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 21 0 14 21 0 14 14405881 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 15 0 29 0 15 14 15087977 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 7 15 0 22 0 15 12390698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 6 0 28 6 0 28 10889822 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall103 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 20 0 3 20 0 3 6507913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 11 20 13 0 31 15548784 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 7 0 20 7 0 20 9941002 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 11 0 31 0 11 20 14071247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 7 0 31 7 0 31 12376448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall104 (g : Table s a b c d e) (h0 : R 1 a b) (h3 : R 2 a d) (h4 : R 5 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 2 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 9 19 9 0 28 12218597 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 17 11 8 9 19 14332193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 11 0 6 11 0 6 6825557 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 11 0 19 11 0 19 12146168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 17 0 23 0 17 6 13190905 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall105 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 20 13 0 33 0 13 15594116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 20 0 3 20 0 3 6507913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 12 21 0 20 13 8 16549391 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 21 0 21 0 21 0 12475859 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 4 0 21 4 0 21 7700267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall106 (g : Table s a b c d e) (h2 : R 4 b c) (h3 : R 1 a d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 2 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 12 16 0 28 0 16 15029382 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 22 0 22 0 22 0 13069947 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 4 22 1 5 21 2 9779931 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 21 0 5 16 5 8080477 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 12 0 22 12 0 22 13651115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall107 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 0 a e) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 169 0 121 169 0 121 120144031 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 105 0 166 105 0 166 110921275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 22 166 0 188 0 166 110921275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 148 24 97 172 0 121 120364153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 215 0 190 25 190 0 126862593 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Quint05
