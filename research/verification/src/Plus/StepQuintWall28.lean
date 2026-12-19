import Plus.StepQuintBound
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 8000000
variable {s : Int} {a b c d e p q : Box}

theorem wall336 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 0 b e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 25 10 0 35 0 10 14552137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 13 12 0 25 0 12 12686259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 10 0 11 0 10 1 6507913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 15 8 3 12 11 10643970 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 29 0 15 14 15 0 15087977 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall337 (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 9 14 9 23 0 23 17442341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 8 0 6 8 0 6 5820855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 8 14 0 8 14 0 8891502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 15 8 2 14 9 10544025 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 25 0 21 10 15 6 17063893 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall338 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h5 : R 1 c d) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 8 13 0 21 0 13 11535112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 7 0 10 7 0 10 7029350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 9 22 1 18 13 10 16517370 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 6 16 6 0 22 0 8970540 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 25 0 16 9 16 0 13856406 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall339 (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 9 12 0 21 0 12 11272037 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 19 0 8 19 0 8 10358287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 19 0 8 19 0 8 10358287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 19 7 6 14 12 1 13056438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 16 0 23 9 7 16 15571467 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall340 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h6 : R 0 a e) (h8 : R 2 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 20 3 10 23 0 13 14418125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 9 0 16 9 0 16 10082016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 14 0 19 11 3 16 13586325 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 11 0 10 11 0 10 8811756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 11 0 19 11 0 19 12146168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall341 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h4 : R 2 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 10 0 23 0 10 11272037 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 5 8 15 13 0 23 13728459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 16 2 7 10 8 9505416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 16 0 23 0 16 7 13015827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 8 0 31 0 8 23 12347898 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall342 (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 173 51 173 0 224 129580771 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 117 0 93 117 0 93 87639636 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 117 173 0 117 173 0 119531438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 113 0 257 0 113 144 126462735 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 77 0 316 17 60 256 126114793 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall343 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 2 c d) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 27 8 0 35 0 8 13230979 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 27 0 4 27 0 4 8731282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 9 0 14 9 0 14 9430862 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 4 22 0 18 8 14 14503549 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 22 0 22 0 22 0 13069947 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall344 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 2681 0 739 2681 0 739 1182597042 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 2005 0 2005 0 2005 1191147494 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 677 1955 223 677 1955 223 1161278504 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1955 0 1955 0 1955 0 1161443067 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 673 0 2967 623 50 2917 1186851792 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall345 (g : Table s a b c d e) (h1 : R 1 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 1 c d) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 151 104 151 0 255 138320599 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 205 0 36 205 0 36 72176254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 205 0 54 151 54 82370754 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 205 0 309 0 205 104 172863427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 70 0 309 70 0 309 123564700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall346 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 5 b d) (h8 : R 2 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 12 14 0 26 0 14 13702726 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 12 0 24 12 0 24 14258124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 5 0 24 5 0 24 9203579 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 14 0 24 0 14 10 12961481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 5 0 24 5 0 24 9203579 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall347 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 16 11 0 27 0 11 12920571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 16 0 12 16 0 12 11641710 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 29 0 8 26 3 5 12672341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 10 0 20 2 8 12 10889822 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 6 0 28 6 0 28 10889822 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Quint05
