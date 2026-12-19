import Plus.StepQuintBound
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 8000000
variable {s : Int} {a b c d e p q : Box}

theorem wall36 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 4 c d) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 20 13 0 33 0 13 15594116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 20 0 3 20 0 3 6507913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 7 16 7 0 23 0 9815953 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 11 23 0 21 13 10 17482764 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 16 0 16 0 16 0 9505416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall37 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 3 c d) (h6 : R 0 a e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 12 0 27 0 12 13337254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 9 0 16 9 0 16 10082016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 13 0 16 13 0 16 12117075 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 13 7 5 8 12 0 10064497 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 13 0 23 6 7 16 13919939 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall38 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 2 a d) (h4 : R 0 b d) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 26 0 23 26 0 23 20545501 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 26 0 4 26 0 4 8568066 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 26 0 23 26 0 23 20545501 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 5 0 23 5 0 23 9009798 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall39 (g : Table s a b c d e) (h0 : R 1 a b) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 11 19 11 0 30 13792581 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 11 16 0 16 11 5 13110391 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 16 0 19 16 0 19 14648830 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 16 0 35 0 16 19 17462565 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall40 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 1 b c) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 18 0 16 18 0 16 14258124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 3 15 0 18 0 15 10544025 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 15 0 31 0 15 16 15774141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 10 0 2 10 0 2 3757345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 10 0 31 10 0 31 14792684 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall41 (g : Table s a b c d e) (h1 : R 2 a c) (h2 : R 3 b c) (h5 : R 2 c d) (h6 : R 0 a e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 145 0 234 145 0 234 154759775 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 82 0 14 82 0 14 28466698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 82 0 234 82 0 234 116380713 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 157 77 157 0 234 131274745 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 302 0 157 145 157 0 157381888 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall42 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 18 11 0 29 0 11 13508167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 18 0 11 18 0 11 11822212 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 17 8 4 13 12 11762352 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 13 1 3 11 3 6000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 35 0 17 18 17 0 17832554 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall43 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 2 a e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1105 1044 265 2149 0 1309 1265303404 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1105 0 1685 1105 0 1685 1146429238 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 794 0 2479 0 794 1685 1080231347 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 1363 827 1113 250 1940 1195531533 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1363 0 2167 0 1363 804 1195502306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall44 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1 0 1 1 0 1 840168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 1 0 1 0 1 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 0 1 1 1 0 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 1 0 2 0 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 3 0 1 2 1 0 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall45 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 23 6 0 29 0 6 10493695 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 16 7 6 23 0 13 13919939 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 16 0 11 16 0 11 11146088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 16 8 3 13 11 11002673 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 16 0 22 0 16 6 12574483 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall46 (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 5 0 5 0 5 2970442 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 32 0 6 32 0 6 11641710 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 32 0 20 32 0 20 21254757 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 32 0 25 27 5 20 23577157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall47 (g : Table s a b c d e) (h2 : R 2 b c) (h4 : R 3 b d) (h5 : R 0 c d) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have z1 := tangent g.second 31 0 21 31 0 21 21436637 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 31 0 21 31 0 21 21436637 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 31 0 8 31 0 8 13230979 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 2 0 8 2 0 8 3360672 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Quint05
