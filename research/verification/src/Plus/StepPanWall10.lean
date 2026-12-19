import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem wall120 (g : Table s a b c d e) (h0 : R 1 a b) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 21 15 21 0 36 25349556 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 26 3 5 21 8 15316657 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 18 2 18 0 20 15414279 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 26 0 41 0 26 15 29556725 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 8 20 8 0 28 15178932 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall121 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 36 0 10 36 0 10 20784609 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 17 20 0 37 0 20 25455844 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 17 8 17 0 25 18346661 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 20 6 0 20 6 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 20 25 0 20 25 24494897 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall122 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1481 1522 0 3003 0 1522 2023558449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 1404 1591 1404 0 2995 1965514283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 1779 1860 77 1702 1937 2032621509 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 181 1702 1411 361 1522 1591 1976401275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1585 1937 181 1404 2118 2002193646 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall123 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 282 84 34 366 0 118 218155907 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 164 0 164 0 164 127033853 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 117 229 117 0 346 200910427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 248 173 0 248 173 226902622 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 248 173 0 248 173 226902622 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall124 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h4 : R 5 b d) (h5 : R 2 c d) (h8 : R 0 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 19 0 34 0 19 23634720 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 14 20 14 0 34 21297887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 19 0 39 0 19 20 25934532 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 5 34 5 0 39 14798648 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 19 0 19 0 19 14717336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall125 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 21 14 0 35 0 14 21688706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 21 2 21 0 23 17748239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 3 23 3 0 26 9391485 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 21 23 0 21 23 24074883 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 14 48 0 14 48 28397182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall126 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 20 0 21 20 0 21 22449944 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 14 8 14 0 22 15874507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 22 7 16 6 23 0 21297887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 16 13 16 0 29 20079840 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 28 1 22 7 22 22569891 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall127 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 31 4 7 35 0 11 21269696 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 24 0 24 0 24 18590320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 12 19 5 7 24 0 18182409 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 19 18 0 19 18 20258331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 16 18 12 4 30 22126906 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall128 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 3 0 1 3 0 1 1897366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 2 0 4 0 2 2683281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 0 2 2 0 2 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 2 2 0 2 2 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 3 1 2 2 2 3376388 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall129 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 5 b d) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 41 245 0 286 0 245 219246436 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 183 119 183 0 302 215001860 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 142 0 186 61 81 105 166606722 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 164 203 0 164 203 199875961 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 164 203 0 164 203 199875961 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall130 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 319 56 61 375 0 117 225318441 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 196 123 132 319 0 255 297551004 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 196 56 196 0 252 190317629 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 56 131 0 56 131 93825369 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 123 252 0 123 252 192860571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall131 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 8 22 1 30 0 23 23186202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 27 1 27 0 28 21674870 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 27 14 0 27 14 21297887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 19 0 14 5 14 0 14198591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 8 41 0 8 41 19839354 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
