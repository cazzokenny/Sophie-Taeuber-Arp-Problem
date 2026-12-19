import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall88 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 2 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 1 0 1 1414213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 1 1 1 0 2 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall89 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 1 c e) (h11 : R 5 b f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2402 0 702 1700 702 0 1696939598 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2402 0 1136 2402 0 1136 2336095888 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1496 533 0 1905 124 409 1365082048 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1496 0 1496 1496 0 1496 2115663489 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 51 980 89 498 533 536 979688215 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 176 0 1672 0 176 1496 746704760 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall90 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 2 7 2 0 5656854 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 6 9 0 6 10392304 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 6 9 0 6 10392304 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 3 0 10 0 3 7141428 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 1 0 6 1 0 6 3464101 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall91 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h12 : R 4 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 1 7 1 0 3872983 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 6 0 8 6 0 9797958 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 6 0 8 0 6 7745966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 4 2 0 6 0 4472135 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 6 0 6 6 8485281 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall92 (g : Table s a b c d e f) (h2 : R 0 b c) (h8 : R 1 c e) (h9 : R 3 d e) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 14 0 7 7 7 12124355 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 12 0 14 0 12 13856406 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14 0 14 0 14 0 14000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 12 14 0 12 14 18330302 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall93 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h12 : R 5 c f) (h13 : R 5 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 207 0 60 147 60 0 145739493 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 252 0 45 207 45 0 143718474 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 55 100 0 155 0 100 144913767 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 101 103 0 204 0 103 177242771 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 150 81 53 97 134 0 193367525 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 37 34 203 0 71 166 165701538 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall94 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 5 2 0 5 2 0 4472135 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 8 5 4 4 11313708 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 7 0 9 0 7 8774964 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 6 9 0 7 8 11180339 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 8 1 2 9 7280109 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall95 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h11 : R 2 b f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 1 4 1 0 3000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 4 5 4 0 7483314 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 0 5 9 1 4 9949874 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 5 0 10 0 5 8660254 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 2 3 5 5 8426149 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 0 4 3 0 4 4898979 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall96 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h11 : R 2 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 129 0 64 65 64 0 111427106 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 245 0 177 129 116 61 270691706 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 61 184 0 245 0 184 237284639 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 25 159 202 0 184 177 271497697 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 78 188 78 0 266 188180764 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall97 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 69 0 45 24 45 0 64691575 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 44 25 24 69 0 49 78339006 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 53 7 0 60 0 7 28124722 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 14 39 0 53 0 39 51117511 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 44 39 0 44 39 0 58583274 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 60 45 49 11 94 0 94228445 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall98 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 1 d e) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 7 8 0 7 10583005 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 0 8 9 4 4 13856406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 8 0 13 0 8 12000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 16 0 8 8 8 13856406 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 0 7 2 7 0 8774964 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall99 (g : Table s a b c d e f) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h12 : R 4 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t2 := tangent g.third 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 1 1 2 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall100 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 3 9 3 0 7937253 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 0 2 12 2 0 7211102 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 28 0 14 14 14 0 24248711 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 18 0 28 0 18 26153393 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 14 0 18 14 22449944 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 14 0 4 10 4 9797958 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall101 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 2 d e) (h11 : R 1 b f) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 60 0 17 43 17 0 41844951 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 60 16 0 60 16 0 43817804 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 80 0 44 60 20 24 81486195 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 32 47 8 79 0 55 80504658 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 47 4 0 51 19798989 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 63 47 0 63 47 76954532 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall102 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h13 : R 1 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 0 4 2 2 2 5291502 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 0 4 0 4 0 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall103 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 2 d e) (h11 : R 1 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 62 0 17 45 17 0 42649736 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 62 30 0 62 30 0 60991802 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 57 31 27 62 26 32 92579695 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 57 0 31 57 0 31 59447455 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 58 0 60 0 58 59966657 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 60 1 60 0 61 0 60991802 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall104 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 2 1 7 3 0 6855654 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 3 0 8 3 0 6928203 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 0 4 4 1 3 6244997 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 0 4 6 0 4 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 5 4 0 8 7416198 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 4 6 0 5 5 7681145 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall105 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h12 : R 2 c f) (h13 : R 1 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2053 0 550 1503 550 0 1398499195 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2341 0 288 2053 288 0 1124931997 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1633 0 1306 940 693 613 1945545424 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1021 612 654 1633 0 1266 1939126607 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1401 1 1401 0 1402 1401999643 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 224 1789 782 0 2013 558 1760157947 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall106 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 184 0 54 130 54 0 130215206 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 269 0 85 184 85 0 196226909 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 149 85 64 201 33 116 247826552 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 149 0 80 149 0 80 154402072 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 9 60 84 69 0 144 127561749 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 85 169 0 85 169 169499262 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall107 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 6 4 6 0 9165151 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 4 0 10 3 1 8888194 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 1 0 6 0 1 3316624 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 0 4 5 0 4 6324555 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 2 3 0 4 4472135 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 8 0 4 8 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall108 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 4 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 0 4 2 4 0 5656854 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 16 0 8 8 8 0 13856406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 12 4 0 16 0 4 10583005 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 7 1 7 0 8 7937253 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 14 0 7 14 0 14000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall109 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h11 : R 5 b f) (h12 : R 4 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 6 8 0 6 9797958 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 16 0 8 8 8 0 13856406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 11 4 0 15 0 4 10198039 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 8 8 6 2 14 0 13711309 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
