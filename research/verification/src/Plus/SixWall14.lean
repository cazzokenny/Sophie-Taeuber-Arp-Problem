import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall319 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 4 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 211 0 104 107 104 0 181857086 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 195 0 108 87 108 0 174516474 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 43 141 0 145 39 102 174602405 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 132 59 82 50 141 0 174642491 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 124 80 124 0 204 187659265 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 251 14 64 187 78 187243157 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall320 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 7 3 6 1 9486832 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 8 0 9 0 8 8944271 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 3 0 4 3 0 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 0 7 4 0 7 7483314 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 7 0 5 7 8366600 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall321 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 65 32 0 65 32 0 64498061 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 58 4 46 27 35 15 70420167 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 15 43 9 58 0 52 64676116 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 51 43 0 51 43 0 66226882 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 38 0 55 38 0 55 64652919 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 13 23 68 0 36 55 68753181 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall322 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 1 1 2 0 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 1 1 1 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall323 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 3 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 1 2 1 1 3162277 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 1 1 1 2 0 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall325 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 4 a f) (h11 : R 4 b f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 82 0 41 41 41 0 71014083 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 61 0 41 20 41 0 57628118 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 20 41 0 61 0 41 57628118 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 39 41 0 39 41 0 56550862 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 39 23 34 62 0 57 80864083 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 82 16 14 68 30 68731361 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall326 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h12 : R 1 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 24 0 7 17 7 0 16941074 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 21 0 18 6 15 3 23043437 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 9 0 12 0 9 11618950 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 18 9 9 9 18 0 23811761 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 0 18 0 18 18000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 9 9 0 9 9 12727922 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall327 (g : Table s a b c d e f) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 4 0 4 0 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 2 2 0 4 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 2 4 0 4 2 5291502 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall328 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 8 2 6 2 9591663 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 4 0 5 0 4 4898979 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 4 4 3 8 0 9797958 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 4 0 4 4 5656854 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall329 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h10 : R 1 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 2 1 8 3 0 7280109 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 10 2 6 4 11135528 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 8 7 0 8 7 0 10583005 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 7 3 7 0 10 9539392 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 3 0 2 3 3464101 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall330 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 5 0 11 5 0 10488088 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 1 8 4 6 3 11958260 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 8 0 12 0 8 11313708 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 8 0 7 8 0 10583005 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 0 8 7 0 8 10583005 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 3 11 0 6 8 11090536 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall331 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h12 : R 3 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 4 0 8 4 0 8000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 0 5 3 3 2 7141428 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 6 0 8 0 6 7745966 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 4 2 5 6 0 8944271 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 0 5 5 0 5 7071067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 2 9 0 4 7 8246211 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall332 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 2 a f) (h12 : R 3 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 74 0 37 37 37 0 64085879 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 57 0 44 30 27 17 65475186 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 18 48 0 66 0 48 63498031 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 49 43 5 44 48 0 68403216 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 44 0 44 44 0 44 62225396 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 17 69 26 0 86 64676116 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall334 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 2 c e) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 2 6 2 8 0 9591663 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 4 3 8 0 7 9797958 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 4 0 4 4 0 5656854 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 0 5 0 4 1 4898979 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall335 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 2 c e) (h10 : R 5 a f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 23 0 9 20 3 6 20124611 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 17 6 12 5 18 0 21633307 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 18 9 18 17 10 17 35735136 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 6 3 0 9 0 6708203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 0 18 0 18 18000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 6 0 10 6 10954451 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall336 (g : Table s a b c d e f) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 2 c e) (h10 : R 5 a f) (h12 : R 2 c f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 2 5 0 2 4472135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 3 0 3 0 3000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 0 6 3 0 6 6000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 5 0 5 0 5 5000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 2 0 2 1 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall337 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 3 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 21 0 10 11 10 0 17888543 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 19 0 12 7 12 0 17663521 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 14 0 19 0 14 18330302 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 13 12 2 11 14 0 18973665 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 9 12 0 14 7 5 17635192 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 5 19 7 0 24 17635192 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall338 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 3 c e) (h10 : R 5 a f) (h11 : R 5 b f) (h13 : R 4 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 7 11 0 7 12409673 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 1 3 7 0 4 7416198 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 6 0 11 0 6 9797958 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 9 0 6 9 0 10392304 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 0 12 4 7 5 14662878 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 11 1 2 12 8426149 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall339 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2105 0 1042 1063 1042 0 1816880843 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1946 0 1078 868 1078 0 1741692280 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 612 1407 0 1203 816 591 1742400929 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1130 1020 387 743 1407 0 1740704167 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2035 0 1237 798 1237 1872009882 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 777 1872 635 142 2507 1868864093 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall341 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 3 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20 0 10 10 10 0 17320508 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 18 0 10 8 10 0 16124515 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 16 0 14 9 7 19974984 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 12 12 4 8 16 0 19183326 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 19 0 12 7 12 17663521 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 4 20 8 0 24 19183326 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall342 (g : Table s a b c d e f) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h10 : R 2 a f) (h11 : R 3 b f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 56 0 39 17 39 0 53357286 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 81 17 8 74 24 1 63521649 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 14 34 0 48 0 34 45912961 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 33 34 0 33 34 0 47370877 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 76 0 56 20 56 73321211 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 74 0 91 22 52 39 103749698 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall343 (g : Table s a b c d e f) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h10 : R 4 a f) (h11 : R 3 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 1 2 1 3 3741657 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 2 0 2 1 1 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
