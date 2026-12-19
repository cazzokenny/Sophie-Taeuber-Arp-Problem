import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall44 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 2 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 620 0 310 310 310 0 536935750 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 816 0 196 620 196 0 530524269 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 845 0 167 817 28 139 530514844 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 183 445 0 628 0 445 600745370 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 417 346 99 318 445 0 601106479 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 101 159 614 260 0 773 613741802 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall45 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 0 8 5 8 0 12000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 17 0 4 13 4 0 10954451 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 9 0 17 0 9 15000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 2 0 8 0 2 5291502 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 12 9 0 12 9 14696938 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall46 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 5 4 5 0 8062257 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 1 3 9 0 4 8426149 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 2 0 8 2 0 5656854 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 4 0 8 0 4 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 4 0 7 4 7483314 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall47 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 0 c e) (h9 : R 1 d e) (h11 : R 4 b f) (h12 : R 5 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 52 0 14 38 14 0 35496478 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 91 0 39 52 39 0 74679314 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 60 32 18 91 1 49 90415706 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 9 30 0 39 0 30 37947331 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 60 30 0 60 30 0 60000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 39 39 49 0 78 10 78249600 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall48 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h11 : R 4 b f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 2 7 2 0 5656854 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 18 0 9 9 9 0 15588457 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 14 4 0 18 0 4 11313708 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 6 0 8 0 6 7745966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 6 0 6 6 0 8485281 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 9 4 0 9 4 8485281 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall49 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h9 : R 1 d e) (h11 : R 5 b f) (h12 : R 1 c f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 7 7 7 0 12124355 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 0 7 14 0 7 14000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 14 0 14 0 14 14000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 5 2 0 7 0 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 3 2 0 5 0 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 7 7 0 14 0 12124355 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall50 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h12 : R 4 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 6 0 3 3 3 0 5196152 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 0 6 6 6 0 10392304 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 8 0 4 8 0 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 8 0 6 8 9797958 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall51 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 0 4 9 4 0 9380831 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 0 3 13 3 0 9327379 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 7 0 16 4 3 14662878 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 11 2 0 13 0 2 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 7 0 11 7 0 12409673 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall52 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 78 0 23 55 23 0 55308227 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 78 24 0 78 24 0 61188234 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 52 21 0 63 10 11 50249378 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 13 39 0 52 0 39 50348783 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 26 58 11 15 69 0 58881236 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 14 70 14 0 84 0 46432747 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall53 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 90 44 0 90 44 0 88994381 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 90 34 0 90 34 0 78230428 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 0 1 11 1 0 4795831 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 12 0 12 0 12 12000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 90 0 78 12 78 89196412 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 78 0 78 0 78 0 78000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall54 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 3 2 11 5 0 11224972 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 5 0 13 5 0 11401754 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 4 0 9 1 3 7937253 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 0 4 6 0 4 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 11 1 4 12 0 10908712 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 12 4 0 12 4 9797958 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall55 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 74 23 7 67 30 0 66264621 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 74 30 0 74 30 0 66633324 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 32 23 0 50 5 18 44452221 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 28 30 0 58 0 30 50793700 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 32 72 8 24 80 0 71105555 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 25 50 25 0 75 0 55901699 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall56 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 73 7 15 58 22 0 54653453 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 73 22 0 73 22 0 56674509 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 69 16 10 73 12 14 63403469 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 16 53 0 69 0 53 67119296 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 38 14 38 0 52 0 50079936 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 46 48 0 46 48 66452990 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall57 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h12 : R 2 c f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 0 2 14 2 0 7745966 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 23 0 10 16 7 3 20273134 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 19 0 23 0 19 22649503 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 18 1 0 19 0 6082762 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 18 10 0 18 10 18973665 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall58 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 70 31 2 68 33 0 67941151 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 71 24 0 71 24 0 58378078 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 55 0 27 55 0 27 54497706 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 28 27 0 55 0 27 47339201 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 29 69 13 16 82 0 67727394 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 55 27 0 55 27 54497706 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall59 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 1 d e) (h11 : R 1 b f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 5 5 0 8660254 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 6 0 10 6 0 10954451 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 8 0 16 0 8 13856406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 4 0 8 0 4 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 6 6 0 12 0 10392304 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 6 0 12 0 6 6 10392304 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall60 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 3 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 179 124 0 179 124 0 210694091 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 138 124 0 179 83 41 206666397 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 104 14 0 118 0 14 55749439 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 42 62 0 104 0 62 95141999 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 138 214 0 138 214 0 243030862 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 118 151 97 21 248 0 221628066 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall61 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 1 d e) (h11 : R 1 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 7 7 0 7 7 0 9899494 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 8 0 7 8 0 10583005 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 3 0 7 0 3 5744562 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 8 3 0 11 0 7549834 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 0 1 7 1 3872983 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall62 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 0 b e) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 0 3 3 3 0 5196152 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 0 6 6 6 0 10392304 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 4 8 0 4 8 0 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 6 0 8 6 9797958 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall63 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 67 44 0 67 44 0 76785415 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 93 0 39 67 26 13 81104870 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 38 5 0 43 0 5 20124611 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 15 22 0 37 0 22 33823069 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 50 80 0 50 80 0 89442719 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 58 25 14 44 39 65787536 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall64 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 4 0 9 4 0 8485281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 0 4 9 4 0 9380831 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 4 0 13 1 3 9746794 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 8 0 12 0 8 11313708 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 6 6 0 12 0 10392304 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 3 11 1 4 10 10723805 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall65 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h9 : R 1 d e) (h11 : R 5 b f) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 0 2 1 1 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 2 0 2 1 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
