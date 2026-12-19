import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem wall264 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 0 c d) (h7 : R 0 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1 2 2 3 0 4 3464101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1 0 1 1 0 1 1095445 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 0 2 0 2 0 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 2 1 2 0 3 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 0 1 0 1 774596 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall265 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 17 0 38 17 0 38 27842413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 31 8 11 20 19 25183327 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 20 0 14 20 0 14 18330302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 20 4 20 0 24 18330302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 6 19 6 0 25 12585706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall266 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 5 c d) (h7 : R 0 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 26 11 2 37 0 13 22463303 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 13 0 36 13 0 36 23698101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 13 23 13 0 36 21452272 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 11 36 0 11 36 21799082 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 13 0 13 0 13 10069756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall267 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 135 166 0 301 0 166 208388099 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 135 0 246 135 0 246 199629657 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 99 54 160 0 153 61 153282092 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 215 136 49 166 185 215149715 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 296 0 234 62 234 224194558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall268 (g : Table s a b c d e) (h1 : R 1 a c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 233 0 233 0 233 180481023 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 204 29 204 0 233 179077636 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 262 0 226 88 174 52 229975650 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 321 0 101 262 59 42 191876522 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 116 285 116 0 401 218507665 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall269 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 2 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1 1 3 2 0 4 3000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 3 0 2 1 2 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 3 2 0 3 2 2683281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 2 0 1 2 0 1 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 2 1 0 3 1732050 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall270 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 3 c d) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 2 0 3 2 0 3 2683281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 2 1 2 0 3 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 3 2 1 2 3 3193743 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 0 1 1 0 1 1095445 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall271 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 10 0 11 10 0 11 11489125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 10 35 10 0 45 21908902 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 12 15 0 12 15 14696938 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 10 12 18 22 0 30 26563132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 10 45 10 0 55 24494897 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall272 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 37 0 10 37 0 10 21071307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 24 13 0 37 0 13 21812840 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 24 4 24 0 28 21466252 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 24 7 0 24 7 14198591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 13 28 0 13 28 20899760 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall273 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h8 : R 0 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 0 23 14 0 23 19657059 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 13 0 13 0 13 10069756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 27 9 13 14 22 0 24726503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 13 9 14 22 0 23 23634720 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 27 0 27 0 27 20914110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall274 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 16 0 29 0 16 20079840 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 13 0 20 13 0 20 17663521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 11 15 0 11 15 14071247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 22 14 6 16 20 22503333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 24 15 13 11 28 26551836 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall275 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 1 c d) (h7 : R 0 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 26 21 26 0 47 32569924 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 12 0 21 0 12 9 14696938 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 19 16 5 14 21 21536016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 19 21 0 19 21 21881499 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 12 0 12 0 12 9295160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
