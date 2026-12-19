import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem wall288 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 158 0 244 158 0 244 215086959 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 158 0 158 0 158 122386273 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 237 146 79 158 225 245449383 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 79 134 111 213 0 245 227702437 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 134 225 0 134 225 190210409 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall289 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 0 17 15 0 17 17492855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 15 0 17 15 0 17 17492855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 10 14 0 10 14 12961481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 20 14 20 0 34 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 25 15 15 10 30 27658633 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall290 (g : Table s a b c d e) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 10 23 10 0 33 18330302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 21 6 11 10 17 18862661 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 13 0 28 13 0 28 20899760 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 10 28 10 0 38 19899748 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 12 32 2 10 34 22072607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall291 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 5 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 5 b e) (h8 : R 0 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 10 15 15 25 0 30 27658633 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 20 14 20 0 34 24000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 15 0 25 0 15 10 17748239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 10 0 14 10 0 14 12961481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 15 10 15 0 25 17748239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall292 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1 1 3 2 0 4 3000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 3 1 1 2 2 2569046 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 0 1 2 0 1 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 2 0 2 0 2 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 2 0 1 2 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall293 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 35 0 11 35 0 11 21494185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 30 6 5 36 0 11 21297887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 14 8 14 0 22 15874507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 16 13 16 0 29 20079840 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 20 21 0 20 21 22449944 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall294 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 5 b d) (h6 : R 1 a e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 21 14 0 35 0 14 21688706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 21 0 23 21 0 23 24074883 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 21 2 21 0 23 17748239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 3 23 3 0 26 9391485 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 14 48 0 14 48 28397182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall295 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 4 b c) (h5 : R 2 c d) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 0 36 15 0 36 25455844 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 25 6 15 10 21 22248595 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 10 26 10 0 36 19287301 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 9 0 25 9 0 25 16431676 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 9 21 9 0 30 16595180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall296 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 4 b c) (h4 : R 2 b d) (h5 : R 1 c d) (h7 : R 0 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 7 23 0 30 0 23 22596459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 27 0 25 7 20 5 23874672 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 29 3 6 23 9 17076299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 9 25 0 9 25 16431676 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 27 0 27 0 27 20914110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall297 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 2 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 5 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 1146 2649 1146 0 3795 2104968978 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 1379 1920 1258 121 3178 2075913292 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2175 0 1438 2175 0 1438 1937312571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 916 3178 916 0 4094 1999172628 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1025 2883 0 1025 2883 1883106476 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall298 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 289 0 239 289 0 239 287897898 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 290 0 290 0 290 224633034 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 19 137 19 0 156 57794463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 205 376 0 205 376 304131550 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 85 156 0 85 156 126142776 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall299 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 0 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 236 134 236 0 370 267144904 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 304 0 236 68 236 0 229510784 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 121 0 129 121 0 129 136860512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 183 149 183 0 332 229812532 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 121 69 121 0 190 137125489 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
