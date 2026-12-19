import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall270 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 166 59 12 154 71 0 153062078 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 155 124 0 166 113 11 202600592 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 30 125 62 155 0 187 205779007 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 124 74 0 124 74 0 135469553 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 124 0 185 0 124 61 174653943 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 111 185 0 111 185 202657346 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall271 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 4 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 181 90 0 181 90 0 180499307 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 133 66 0 133 66 0 132499056 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 133 0 133 0 133 133000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 135 117 0 135 117 0 177735758 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 135 58 87 48 145 0 177710438 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 28 262 28 0 290 0 124322162 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall272 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 2 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 3 0 6 3 0 6000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 5 6 5 0 9219544 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 11 6 11 0 17 15905973 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 2 0 7 0 2 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 6 0 13 0 6 10954451 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 13 1 18 0 14 5 18303005 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall273 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 2 2 2 0 3464101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 3 0 4 2 1 4795831 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 1 3 0 3 3741657 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 3 0 2 1 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 4 1 1 5 4358898 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall274 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 3 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 8 6 8 0 12649110 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 8 0 14 4 4 14422205 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 7 0 10 0 7 9539392 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 7 0 7 7 0 9899494 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 1 0 8 0 1 3872983 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 8 0 16 0 8 8 13856406 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall275 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 24131 0 7057 17074 7057 0 17052380625 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13141 13373 0 14874 11640 1733 19869995344 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4338 5893 9257 10231 0 15150 16591318543 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 14486 6327 11575 2911 17902 0 19613161881 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 22630 0 9257 13373 9257 18255951659 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10621 11575 0 10621 11575 15680438450 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall276 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 3 0 3 3 0 4242640 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 3 3 0 5 5099019 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 2 0 3 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 3 0 3 3 4242640 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 5 0 2 5 4472135 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall277 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 2 2 0 4 3464101 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 2 0 2 2 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 4 0 2 2 3464101 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall278 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 2 0 4 2 0 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 3 0 4 2 1 4795831 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 2 2 0 3 3316624 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 2 2 1 4 0 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 2 0 3 2 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 4 0 2 4 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall279 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 65 33 0 65 33 0 65498091 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 52 51 0 65 38 13 80380345 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 23 11 37 33 1 47 56053545 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 43 62 0 43 62 0 73020545 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 51 37 0 51 37 61432890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 24 9 61 0 33 37 58736700 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall280 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 4 0 7 4 0 7483314 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 5 0 7 4 1 8306623 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 4 0 1 3 2645751 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 9 0 6 9 0 10392304 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 9 0 5 5 4 8602325 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 4 1 4 0 4898979 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall281 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h10 : R 2 a f) (h12 : R 1 c f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 272 0 207 65 207 0 264119291 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 196 109 0 273 32 77 231484340 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 75 121 0 196 0 121 181082853 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 14 95 14 0 109 0 53441556 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 216 207 0 216 207 299038459 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall283 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h8 : R 2 c e) (h10 : R 2 a f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 24 0 19 5 19 0 23473389 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 18 0 24 7 11 27258026 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 0 7 13 0 7 13490737 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 19 6 1 18 7 16278820 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 19 19 0 19 19 26870057 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall285 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 15 0 7 8 7 0 12688577 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 9 0 13 7 2 15165750 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 0 5 4 0 5 6324555 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 11 0 7 11 0 12409673 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 11 3 2 9 5 10295630 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 7 3 0 10 7141428 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall286 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 4 0 7 4 0 7483314 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 4 3 0 6 5656854 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 9 0 4 9 0 8485281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 7 1 3 4 4 6855654 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 6 0 2 4 4472135 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall287 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h7 : R 1 b e) (h9 : R 5 d e) (h10 : R 1 a f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 231 107 4 227 111 0 226419963 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 213 164 0 231 146 18 274670711 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 24 285 0 213 96 189 292726835 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 164 0 190 0 164 26 188212645 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 12 96 12 0 108 0 49477267 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall288 (g : Table s a b c d e f) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 3 c e) (h9 : R 2 d e) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 0 3 10 3 0 8306623 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t2 := tangent g.third 0 7 0 7 0 7 7000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 0 8 0 7 1 7937253 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 6 0 13 0 6 10954451 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 5 3 0 6 2 5916079 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall289 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 3 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 826 0 413 413 413 0 715336983 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 399 524 0 603 320 204 768328054 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 174 429 0 603 0 429 577349980 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 413 429 0 413 429 0 595276406 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 617 0 395 222 395 0 575677861 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 267 670 138 129 808 642205574 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall290 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h10 : R 2 a f) (h12 : R 3 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 6 6 6 0 10392304 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 7 0 8 4 3 10148891 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 9 0 13 0 9 12369316 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 7 2 5 9 0 11045361 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 0 7 4 7 0 10246950 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 3 12 5 0 15 11874342 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall291 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h12 : R 1 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 91 0 24 67 24 0 61579217 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 33 65 0 49 49 16 78192071 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 32 0 42 0 32 40792156 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 65 32 33 32 65 0 85796270 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 42 65 0 42 65 0 73891812 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 32 32 0 32 32 45254833 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall292 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 92 0 25 67 25 0 63047601 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 33 62 0 47 48 14 75046652 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 34 0 44 0 34 42848570 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 67 33 34 33 67 0 88442071 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 44 62 0 44 62 0 73864741 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 29 34 0 29 34 44407206 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall293 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 3 0 7 3 0 6480740 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 8 0 7 6 2 10392304 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 3 0 5 0 3 4582575 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 6 0 5 6 0 7745966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 3 5 0 8 0 7416198 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 5 0 3 5 5477225 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
