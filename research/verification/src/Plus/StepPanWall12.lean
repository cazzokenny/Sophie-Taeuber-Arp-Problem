import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem wall144 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 0 26 15 0 26 21633307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 15 25 7 8 32 23379478 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 11 25 0 11 25 18165902 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 19 7 19 0 26 19395875 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 8 31 8 0 39 18330302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall145 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 11 0 12 11 0 12 12585706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 11 35 11 0 46 23121418 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 11 9 11 0 20 13834738 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 21 0 27 21 0 27 26084478 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 10 46 10 0 56 24738633 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall146 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 17 0 15 17 0 15 17492855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 17 0 17 0 17 13168143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 25 7 10 15 17 0 21213203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 15 0 25 15 0 25 21213203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 25 10 25 0 35 25980762 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall147 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 22 13 0 35 0 13 21085540 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 10 12 12 22 0 24 23392306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 25 1 14 12 14 18702940 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 14 0 25 1 13 12 17849369 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 35 2 10 25 12 21071307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall148 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 1954 0 1782 1954 0 1782 2044121718 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1365 477 1264 1842 0 1741 1926600373 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 2007 1626 113 1894 1739 2044638403 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 1417 1629 1417 0 3046 1993661204 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1364 1739 1364 0 3103 1990651350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall149 (g : Table s a b c d e) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 5 b e) (h8 : R 0 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 2 0 2 0 2 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 2 2 2 0 4 2683281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 0 4 1 0 4 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 2 0 2 0 2 0 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 4 1 0 5 2323790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall150 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 22 0 24 22 0 24 25171412 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 14 0 17 14 0 17 16899704 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 21 19 8 13 27 25337718 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 13 11 13 0 24 16522711 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 14 10 14 0 24 16899704 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall151 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 147 157 0 304 0 157 206116957 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 127 169 127 0 296 188236553 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 171 186 20 152 205 205615660 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 195 131 38 157 169 196671299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 170 205 0 170 205 204499388 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall152 (g : Table s a b c d e) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 2 0 2 0 2 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 0 2 2 0 2 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 1 1 1 0 2 1341640 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 3 0 4 1 2 2 3464101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 2 2 2 0 4 2683281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall153 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 9 16 22 0 25 24726503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 25 1 25 0 26 20124611 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 25 13 0 25 13 19748417 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 13 0 16 13 0 16 15798734 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 9 39 0 9 39 20523157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall154 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 1 c d) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 3 0 3 0 3 2323790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 3 3 0 3 3 3286335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 3 1 0 3 1 1897366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 3 3 0 3 3 3286335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall155 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 31 9 4 40 0 13 23987496 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 14 17 0 31 0 17 21424285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 31 10 14 17 24 27842413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 17 5 0 17 5 10099504 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 9 24 0 9 24 16099689 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
