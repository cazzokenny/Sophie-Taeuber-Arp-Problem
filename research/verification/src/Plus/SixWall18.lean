import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall416 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 4 a e) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 1 1 1 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 2 0 2 1 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 1 0 2 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall417 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1420 0 1041 1030 390 651 1674616373 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 989 432 630 1421 0 1062 1682729924 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 484 1229 0 1713 0 1229 1643202056 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1383 1449 0 1383 1449 0 2001982517 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 394 2323 0 806 1911 412 1890749057 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1713 220 1713 0 1933 0 1920439793 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall418 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h8 : R 3 c e) (h10 : R 5 a f) (h11 : R 4 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 1 1 1 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 2 0 2 1 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 1 0 2 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall419 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h10 : R 5 a f) (h11 : R 4 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 4 2 2 2 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 1 1 4 2 0 4358898 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 3 0 2 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 3 0 2 3 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 2 1 1 3 3316624 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall420 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h8 : R 4 c e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 64 0 42 64 0 42 73321211 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 52 12 31 64 0 43 73212020 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 52 33 66 52 33 66 121045446 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 27 33 0 27 33 0 42213741 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 33 0 9 24 9 22649503 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 27 0 84 9 18 66 64899922 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall421 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 5 b e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 5 5 2 3 8124038 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 3 3 7 0 6 8660254 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 5 0 7 0 5 6708203 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 5 0 4 5 0 6324555 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 9 2 1 8 3 7280109 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 0 7 0 7 0 7000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall422 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 142 0 107 142 0 107 174321541 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 95 47 67 142 0 114 173686499 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 58 112 0 170 0 112 159799874 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 130 139 0 130 139 0 190105234 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 35 198 51 37 196 53 195994897 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 170 28 170 0 198 0 196010203 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall423 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h8 : R 4 c e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 4 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 4 7 0 4 7483314 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 1 3 7 0 4 7416198 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 3 5 3 5 3 9695359 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 5 0 3 5 0 5477225 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 4 0 5 4 6324555 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 8 1 1 9 5916079 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall424 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 4 b e) (h8 : R 4 c e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 10 16 0 10 17888543 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 3 9 16 2 10 20469489 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 15 0 12 10 5 18303005 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 11 15 0 11 15 0 18165902 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 12 14 0 12 14 18330302 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 8 0 20 2 6 14 16852299 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall425 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) (h11 : R 5 b f) (h12 : R 3 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 83 0 22 61 22 0 56284989 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 67 0 83 0 67 81443231 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 34 0 43 0 34 42047592 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 66 29 39 27 68 0 86342341 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 33 39 0 33 39 50734603 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 54 0 67 0 54 13 65726706 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall426 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2418 0 1230 1188 1230 0 2106034187 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1159 1299 0 1626 832 467 2001564138 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 686 473 792 1159 0 1265 1645764563 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1047 1010 1047 0 2057 0 1791967912 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1584 0 792 792 792 1371784239 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 823 1961 316 507 2277 1909996335 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall427 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 85 0 44 41 44 0 74458041 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 46 46 0 62 30 16 73810568 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 46 0 46 46 0 46 65053823 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 23 46 0 23 46 0 46000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 46 23 23 23 46 60852280 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 23 11 79 11 23 67 73959448 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall428 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h13 : R 4 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2044 0 1244 800 1244 0 1880940190 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1179 998 0 1604 573 425 1738090619 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1068 111 1185 1179 0 1296 1744605112 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 766 1839 623 143 2462 0 1839471391 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1296 887 298 998 1185 1727054139 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1056 1075 1056 0 2131 1839982608 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall429 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 5 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 1 2 1 1 3162277 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 2 2 0 3 3316624 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 3 2 0 3 2 3464101 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 2 1 1 2 3162277 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 2 1 1 2 1 3162277 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall430 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 5 d e) (h10 : R 2 a f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 3 1 3 0 3872983 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 2 0 4 1 1 3872983 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 1 2 3 0 3 4123105 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 3 3 0 3 3 4242640 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 3 0 2 2 3316624 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 2 0 3 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall431 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 774 0 387 387 387 0 670303662 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 278 532 0 511 299 233 699582018 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 270 413 0 683 0 413 627366718 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 361 361 361 0 722 0 625270341 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 405 308 142 263 450 0 586801499 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 263 709 181 82 890 659832554 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall432 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 216 0 108 108 108 0 187061487 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 79 166 0 162 83 83 216552534 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 84 104 0 188 0 104 168190368 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 109 160 0 109 160 0 186761880 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 109 56 56 53 112 0 145876660 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 109 0 218 55 54 164 211206060 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall433 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h13 : R 4 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 19685 0 11894 7791 11894 0 18077597849 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6173 13389 0 13709 5853 7536 17615569987 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10362 10362 0 20724 0 10362 17947510468 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6895 18837 6251 644 25088 0 17518233900 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14551 4170 9219 5332 13389 0 17454418265 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10557 10557 10557 0 21114 18285260375 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall434 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h12 : R 3 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20725 0 10362 10363 10362 0 17948087809 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7015 13389 0 12868 7536 5853 17615950016 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7791 11894 0 19685 0 11894 18077597849 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10557 10557 10557 0 21114 0 18285260375 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 12026 9220 4169 7857 13389 0 17454273602 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 644 6251 18837 6895 0 25088 17518233900 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall435 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 4 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 215 0 107 108 107 0 185905890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 156 48 65 91 113 0 176156180 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 47 135 0 156 26 109 173893645 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 126 57 126 0 183 0 173896520 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 124 77 124 0 201 185666367 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 246 10 59 187 69 174547987 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall436 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h12 : R 1 c f) (h13 : R 5 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 24 2 5 19 7 0 17635192 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 0 14 4 11 3 17291616 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 10 4 15 0 14 17888543 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 13 12 2 11 14 18973665 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 0 18 0 18 18000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 14 5 14 0 19 0 18330302 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall437 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h13 : R 4 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 8 3 8 0 10583005 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 7 6 3 4 10816653 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 2 4 9 0 6 10198039 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 11 3 1 14 0 10148891 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 11 0 11 0 11 11000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 1 7 8 0 8 11269427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
