import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall392 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 14 0 14 14 0 19798989 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 21 0 11 15 6 5 20639767 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 9 0 12 0 9 11618950 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 20 9 11 9 20 0 26057628 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 9 11 0 9 11 14071247 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 20 5 6 14 11 20099751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall393 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 1 1 1 1 2449489 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 2 0 1 1 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall394 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h10 : R 2 a f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 6 2 6 0 7745966 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 4 0 8 2 2 7745966 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 4 0 6 0 4 5656854 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 1 3 0 4 0 3872983 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 8 0 4 8 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 8 1 0 9 4123105 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall395 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 3 d e) (h11 : R 5 b f) (h12 : R 4 c f) (h14 : R 0 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 18 7 1 17 8 0 16941074 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 18 0 18 0 18 18000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 8 1 0 9 0 4123105 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 8 0 5 8 0 8944271 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 23 2 23 0 25 0 24919871 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 9 18 18 0 27 29849623 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall396 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20 7 6 14 13 0 22000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 19 11 0 20 10 1 20952326 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 0 9 6 0 9 10392304 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 13 18 0 13 18 0 21633307 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 9 0 18 9 18000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 11 4 0 15 10198039 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall397 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 71 26 26 45 52 0 81902380 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 54 48 0 71 31 17 80789850 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 41 0 54 0 41 52411830 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 48 41 0 48 41 0 62737548 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 48 0 48 0 48 0 48000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 31 69 5 26 74 67549981 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall398 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h10 : R 2 a f) (h12 : R 3 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 51 21 15 36 36 0 58711157 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 32 41 0 51 22 19 61814237 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 24 51 0 75 0 51 71056315 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 43 40 11 32 51 0 65306967 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 62 0 62 0 62 0 62000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 13 17 71 30 0 88 70647009 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall399 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 3 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1046 1439 0 1046 1439 0 1735046973 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2464 0 701 2151 313 388 1832091427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 455 1497 0 1952 0 1497 1898230491 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1239 558 727 512 1285 0 1629632167 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1235 1428 0 1235 1428 1878073480 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1105 1023 416 689 1439 0 1734108993 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall400 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 3 5 0 3 5477225 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 6 5 6 0 9797958 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 8 0 11 0 8 10583005 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 1 1 2 0 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 6 7 0 6 7 9165151 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 6 3 0 7 2 6403124 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall401 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 73 0 53 73 0 53 87965902 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 249 0 176 73 176 0 238058816 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 76 213 0 289 0 213 278827903 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 21 9 21 0 30 0 28618176 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 183 197 0 183 197 268518155 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 40 176 53 29 187 42 181612224 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall402 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 2 a f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 3 1 3 0 3872983 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 2 4 1 1 4358898 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 4 0 5 0 4 4898979 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 2 4 0 4 2 5291502 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 2 0 3 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall403 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 95 0 60 95 0 60 106770782 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 251 0 156 95 156 0 232327355 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 80 206 0 286 0 206 274583320 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 29 12 0 41 0 12 28982753 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 41 165 197 0 206 156 281927295 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 36 156 60 20 172 44 170364315 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall404 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 54 20 32 22 52 0 67764297 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 66 0 22 54 12 10 52535702 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 14 52 0 66 0 52 64498061 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 39 13 39 0 52 0 50348783 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 29 67 9 20 76 65779936 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 16 76 16 0 92 51845925 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall405 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h12 : R 3 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 408 405 0 408 405 0 574873899 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 574 0 332 408 166 166 594625932 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 184 517 0 701 0 517 676420727 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 500 423 94 406 517 0 712856226 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 405 0 737 0 405 332 657985562 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 127 158 673 285 0 831 669855208 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall406 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 4 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1673 0 1404 269 1404 0 1651232267 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2346 0 673 1673 673 0 1644623665 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 514 1246 0 1760 0 1246 1683271814 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1168 970 276 892 1246 0 1683591399 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 306 485 1868 791 0 2353 1867410238 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2077 0 607 1470 607 1467320346 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall407 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 402 0 451 352 50 401 600086660 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 725 0 322 403 322 0 602674041 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 210 508 0 718 0 508 686603233 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 476 394 114 362 508 0 686017492 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 117 181 706 298 0 887 704195285 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 238 322 402 0 560 164 627372297 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall408 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 11 11 0 11 15556349 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 20 0 9 11 9 0 16703293 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 15 0 15 7 8 19646882 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 13 11 4 9 15 0 19339079 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 4 20 8 0 24 19183326 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 16 11 0 16 11 18761663 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall410 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 128 0 112 95 33 79 166081305 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 128 0 108 128 0 108 166276877 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 45 136 0 181 0 136 175316856 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 149 115 21 128 136 0 200217381 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 40 44 197 84 0 241 196346632 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 141 0 187 0 141 46 181253965 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall411 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 5 5 0 8660254 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 6 10 0 6 10954451 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 10 0 8 6 4 12000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 7 3 5 10 0 12288205 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 2 12 5 0 14 11661903 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 6 0 6 6 8485281 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall413 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 2 c e) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 187 0 151 36 151 0 183502043 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 221 41 34 187 75 0 178868666 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 86 113 83 199 0 196 255419263 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 96 113 0 96 113 0 147295621 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 226 0 179 47 179 221058815 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 74 0 96 0 74 22 93445171 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall414 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 2 c e) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20 0 15 5 15 0 19364916 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 24 3 4 20 7 0 17888543 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 12 15 16 8 19 32984845 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 12 0 8 12 0 13856406 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 22 0 15 7 15 20856653 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 0 2 6 2 5291502 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall415 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 4 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 197 0 148 49 148 0 190808804 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 217 29 43 197 49 23 179393422 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 67 146 0 111 102 44 174573766 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 106 146 0 106 146 0 175931804 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 164 0 118 46 118 157416644 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 134 141 0 134 141 194391357 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
