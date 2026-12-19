import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall294 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 2 2 2 0 3464101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 4 0 4 3 1 5567764 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 3 0 3 3 0 4242640 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 2 2 0 4 0 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 3 1 0 4 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall295 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 18 0 5 13 5 0 12449899 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 10 0 15 0 10 14142135 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 2 0 8 0 2 5291502 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 10 0 5 10 0 10000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 10 0 3 10 0 7745966 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 10 0 5 5 8660254 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall296 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 2 0 3 0 2 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall298 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 5 0 5 5 0 7071067 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 5 0 5 0 5 5000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 10 0 5 10 0 10000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 5 0 5 5 0 7071067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 5 0 1 4 3000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall299 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 234 0 68 166 68 0 164924225 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 224 0 80 144 80 0 171580884 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 171 0 151 20 151 169826381 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 55 181 0 73 163 18 161561133 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 98 100 90 8 190 170704422 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 110 71 110 0 181 0 166493243 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall301 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 11 0 14 11 0 17549928 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 21 0 9 14 7 2 18138357 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 18 0 21 0 18 20784609 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 13 2 13 0 15 0 14866068 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 4 15 3 19 21424285 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 15 0 14 4 11 3 17291616 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall302 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 3 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 3 0 2 3 0 3464101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 1 3 0 1 2449489 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 0 3 0 3 0 3000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 2 2 2 4 5291502 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 2 1 2 3 0 4123105 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall303 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 2 a f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 5 2 5 0 6708203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 3 7 2 1 7071067 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 7 0 9 0 7 8774964 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 4 0 5 0 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 7 2 5 2 7 8544003 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 5 5 0 5 7071067 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall304 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h11 : R 3 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 1 2 1 3 3741657 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 1 2 0 2 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall305 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 3 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 5 2 5 0 6708203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 3 7 2 1 7071067 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 7 0 9 0 7 8774964 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 4 0 5 0 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 7 2 5 2 7 8544003 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 5 0 5 5 0 7071067 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall306 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 4 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 64 0 32 32 32 0 55425625 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 83 0 49 34 49 0 75716576 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 19 64 0 83 0 64 80796039 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 19 7 19 0 26 0 25039968 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 67 39 30 38 68 92103202 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 81 0 22 59 22 55497747 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall307 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h10 : R 5 a f) (h11 : R 4 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 4 8 0 4 8000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 0 11 4 11 0 14456832 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 10 0 15 0 10 14142135 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 14 7 4 10 11 17088007 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 11 4 1 10 5 10440306 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall308 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 2 b e) (h8 : R 1 c e) (h11 : R 5 b f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 15 0 4 11 4 0 10198039 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 21 0 13 15 6 7 22583179 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 21 0 21 0 21 21000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 21 13 0 21 13 23366642 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 8 0 29 0 8 21 20000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall310 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 1 2 1 1 3162277 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall311 (g : Table s a b c d e f) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 3 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 9 0 7 9 0 11224972 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 5 9 2 3 10295630 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 8 0 11 0 8 10583005 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 2 0 8 0 2 5291502 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 11 6 7 12 5 19519221 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 4 5 4 9 0 11704699 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall312 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 2 a f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 2 1 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 3 1 1 3872983 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 3 0 4 0 3 3872983 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 2 1 2 3 0 4123105 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 1 3 0 2 3316624 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 0 3 3 0 3 4242640 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall313 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 2 a f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 1 1 1 2449489 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 1 1 0 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall314 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 4 a f) (h11 : R 4 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 4 4 4 0 6928203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 11 0 11 0 11000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 10 0 11 0 10 10954451 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 4 0 6 4 0 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 8 9 8 6 11 19390719 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 15 0 4 11 4 10198039 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall315 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h10 : R 1 a f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 845 48 214 631 262 0 630066663 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 776 0 276 500 276 0 593444184 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 583 0 514 69 514 578902409 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 197 648 0 262 583 65 579074261 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 346 353 346 0 699 603317495 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 423 273 423 0 696 0 640224179 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall316 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h13 : R 3 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall317 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 2 2 0 3464101 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 0 2 1 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 3 1 0 4 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 4 0 2 3 3872983 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall318 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 6 0 8 6 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 0 3 4 2 1 5656854 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 11 0 12 0 11 11958260 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 1 10 0 11 0 10954451 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 9 4 0 13 9380831 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 6 1 14 1 6 9 13152946 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
