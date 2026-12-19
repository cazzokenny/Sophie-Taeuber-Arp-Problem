import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall344 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h10 : R 4 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 4 1 4 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 3 0 2 2 1 3316624 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 3 0 2 3 0 3464101 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 2 2 1 4 4472135 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 0 2 2 2 3464101 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall345 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h8 : R 4 c e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 2 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 6 5 0 6 7745966 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 3 2 5 5 0 8124038 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 4 7 7 4 7 14491376 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 3 0 4 3 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 6 4 1 10 9165151 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall346 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 4 c e) (h10 : R 5 a f) (h11 : R 4 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 63 0 48 63 0 48 77768888 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 70 6 22 48 28 0 58617403 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 27 54 0 35 46 8 60959002 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 35 54 0 35 54 0 61481704 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 46 51 16 30 67 76863515 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 28 48 3 25 51 53357286 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall347 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 4 c e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 176 0 116 176 0 116 202069295 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 113 25 66 137 1 90 156492811 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 69 151 0 94 126 25 166622327 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 113 151 0 113 151 0 184732238 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 127 134 39 88 173 205963589 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 94 0 206 22 72 134 183150211 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall348 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 4 b e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 4 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 10 0 5 10000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 5 5 10 5 5 15811388 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 7 0 5 6 1 8306623 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 7 0 5 7 0 8366600 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 11 0 5 11 10488088 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 10 1 5 11 11445523 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall349 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h10 : R 5 a f) (h12 : R 5 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2338 0 646 1766 572 74 1641192249 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2144 0 781 1363 781 0 1654982477 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1648 0 1648 0 1648 1648000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 709 1632 214 496 1845 1 1604843606 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1950 0 975 975 975 1688749537 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 972 197 1722 0 1169 750 1755349537 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall350 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h10 : R 5 a f) (h12 : R 5 c f) (h13 : R 5 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 85 0 26 64 21 5 63079315 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 78 0 28 50 28 0 59866518 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 58 0 58 0 58 58000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 20 58 7 20 58 7 58412327 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 70 0 35 35 35 60621778 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 42 0 70 0 42 28 64156059 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall351 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 2 c e) (h11 : R 1 b f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 95 0 28 67 28 0 67349832 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 44 50 0 94 0 50 83066238 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 41 44 44 0 85 76151165 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 36 5 36 0 41 0 40693979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 0 50 0 6 44 23748684 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 50 36 0 50 36 60000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall352 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h10 : R 4 a f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 0 3 3 3 0 5196152 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 4 0 2 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 2 2 4 0 4 5291502 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 0 1 2 1 2236067 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall353 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h10 : R 5 a f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 1 2 0 2 2645751 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 0 1 1 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall354 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 245 0 65 180 65 0 166207701 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 99 42 141 141 0 183 223253219 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 80 104 79 184 0 183 237756177 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 104 104 0 104 104 0 147078210 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 104 0 183 104 0 183 195099974 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 85 0 104 0 85 19 102249694 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall355 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 252 0 74 178 74 0 178381613 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 112 29 128 141 0 157 208405854 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 92 116 157 112 96 177 301489634 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 111 116 0 111 116 0 160474297 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 111 0 157 111 0 157 186692260 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 96 0 28 68 28 67764297 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall356 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 5 a f) (h12 : R 3 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 4 7 0 4 7483314 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 1 5 7 0 6 9110433 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 2 6 5 0 8 8717797 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 6 0 4 6 0 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 6 0 4 6 6928203 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 4 4 0 7 1 6855654 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall358 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h11 : R 4 b f) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 21 0 6 15 6 0 14696938 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 3 13 11 4 12 21330729 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 6 5 12 0 11 15099668 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 12 16 0 12 16 0 19595917 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 10 12 10 0 22 18439088 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 12 4 17 0 16 5 20000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall359 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h12 : R 4 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 1 7 8 0 8 11269427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 3 8 2 7 4 11832159 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 9 0 5 9 0 9486832 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 6 8 6 0 14 11489125 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 6 0 7 6 9165151 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall360 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 5 a f) (h12 : R 4 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 8 16 0 8 16000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 0 15 16 0 15 21908902 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 7 15 7 8 14 23388031 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 9 15 0 9 15 0 16431676 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 15 0 8 15 15491933 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 16 8 0 16 8 16000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall363 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h13 : R 3 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 246 0 66 180 66 0 167678263 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 60 60 60 0 120 103923048 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 22 59 0 81 0 59 77955115 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 164 164 0 164 164 0 231931024 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 81 105 119 186 0 224 268892171 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 164 0 224 0 164 60 215814735 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall364 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h11 : R 4 b f) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 3 6 3 0 6708203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 2 5 4 2 5 8717797 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 4 0 7 0 4 6324555 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 6 0 4 6 0 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 2 5 5 0 7 8124038 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 2 7 0 6 3 8246211 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall365 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 3 c e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 4 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 86 0 27 63 23 4 64148265 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 38 11 41 45 4 48 70420167 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 26 54 0 41 39 15 64830548 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 38 54 0 38 54 0 64062469 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 41 0 48 41 0 48 62737548 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 43 52 0 43 52 66873013 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall366 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h8 : R 3 c e) (h9 : R 5 d e) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 0 2 10 2 0 6633249 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 15 0 21 0 15 20124611 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 27 9 12 15 21 31464265 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 21 0 21 0 21 0 21000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 21 0 6 15 6 14696938 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall367 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 3 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 3 0 5 3 0 5477225 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 5 5 0 5 7071067 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 7 0 4 5 2 7211102 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 5 2 5 7 0 9695359 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 5 0 5 5 7071067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 1 9 2 3 7 9486832 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall368 (g : Table s a b c d e f) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 1 a f) (h11 : R 3 b f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 33 33 0 33 33 0 46669047 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 72 2 31 74 0 33 69856996 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 25 50 0 36 39 11 58983048 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 36 50 0 36 50 0 60000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 66 33 33 33 66 87309793 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 73 0 60 13 60 0 71833139 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
