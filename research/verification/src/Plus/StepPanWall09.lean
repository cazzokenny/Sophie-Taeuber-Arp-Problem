import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem wall108 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 3 1 0 4 0 1 2049390 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 2 0 2 0 2 1549193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 3 0 3 0 3 2323790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 3 0 2 1 2 0 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 3 0 1 3 1897366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall109 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 0 c d) (h7 : R 0 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 3 3 3 0 6 4024922 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1 0 2 0 1 1 1341640 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 2 0 4 0 2 2 2683281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 2 1 2 0 3 2190890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 0 1 0 1 774596 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall110 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 0 c d) (h7 : R 0 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 14 27 27 0 41 34796551 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 13 0 13 13 0 13 14240786 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 18 0 28 4 14 14 22072607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 18 8 18 0 26 19162463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 13 0 13 0 13 10069756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall111 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 2 b d) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 22 0 6 22 0 6 12585706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 22 0 25 22 0 25 25690465 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 22 6 22 0 28 21184900 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 16 9 16 0 25 18066543 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 16 28 0 16 28 23186202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall112 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 0 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 147 157 0 304 0 157 206116957 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 127 169 127 0 296 188236553 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 205 69 186 20 254 1 205615660 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 195 131 38 157 169 196671299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 273 0 205 68 205 204799902 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall113 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 11 9 20 20 0 29 25444056 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 11 25 11 0 36 20064894 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 13 24 0 13 24 19349418 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 13 7 13 0 20 14512063 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 9 36 0 9 36 19718012 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall114 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 0 c d) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 25 33 25 0 58 36945906 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 28 5 3 25 8 16229602 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 28 0 28 0 28 0 21688706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 28 5 28 0 33 25266578 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall115 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 52 216 0 268 0 216 203646752 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 127 127 0 254 0 127 170388379 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 218 131 52 166 183 215059061 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 254 39 178 77 216 1 217694740 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 127 183 127 0 310 193821051 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall116 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 0 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 21 0 24 21 0 24 24592681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 10 12 10 0 22 14282856 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 17 8 18 11 14 12 24979991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 14 10 14 0 24 16899704 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 27 0 17 10 17 19426785 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall117 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 125 184 125 0 309 192288845 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 297 0 125 172 125 0 187549993 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 255 38 202 53 240 221263643 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 172 53 131 225 0 184 219076698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 95 239 95 0 334 180723545 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall118 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 5 b d) (h5 : R 3 c d) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 23 0 37 0 23 26529229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 13 17 13 0 30 19146801 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 23 0 23 0 23 17815723 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 23 0 30 0 23 7 22596459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 23 7 0 23 7 13899640 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall119 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 12 0 27 0 12 17389652 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 15 23 15 0 38 23430749 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 23 12 0 23 12 18198901 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 8 15 8 0 23 13505554 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 12 50 0 12 50 26832815 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
