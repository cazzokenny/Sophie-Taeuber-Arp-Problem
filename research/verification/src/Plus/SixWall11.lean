import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall247 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 3 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 2 1 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 3 0 4 0 3 3872983 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 2 2 3 0 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 2 0 3 0 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 2 3 0 5 4582575 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall248 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 3 d e) (h10 : R 2 a f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 91 0 72 19 72 0 88994381 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 41 2 3 40 3 2 20420577 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 38 0 41 0 38 40890096 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 64 38 0 64 38 0 69742383 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 64 41 14 51 54 1 83384650 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 54 18 54 0 72 69713700 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall249 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 5 a f) (h12 : R 1 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 10 0 5 10000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 4 0 8 4 0 8000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 3 0 4 0 3 3872983 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 2 2 2 4 0 5291502 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 8 0 8 0 8 0 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall250 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 8 8 0 8 11313708 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 0 12 8 6 6 17320508 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 9 0 14 0 9 13076696 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 9 0 4 9 0 8485281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 1 4 0 5 0 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 8 4 1 12 10198039 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall251 (g : Table s a b c d e f) (h2 : R 0 b c) (h6 : R 0 a e) (h8 : R 1 c e) (h9 : R 3 d e) (h11 : R 2 b f) (h13 : R 4 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 72 0 21 51 21 0 50823223 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 188 0 220 0 188 32 217660285 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 30 158 0 188 0 158 185590948 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 117 92 0 117 92 0 146724231 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 117 112 200 71 158 154 324635179 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 92 154 66 26 220 190063147 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall252 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 23 0 12 23 0 12 23494680 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 12 0 24 0 12 20784609 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 7 16 12 0 23 22427661 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 7 0 8 7 0 10583005 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 9 3 0 12 0 7937253 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 8 0 24 0 8 16 17888543 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall254 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h9 : R 3 d e) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 2 0 3 0 2 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 2 1 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall255 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h9 : R 3 d e) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 8 0 14 0 8 12649110 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 0 12 6 0 12 12000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 5 0 6 0 5 5916079 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 2 6 0 8 0 7745966 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 13 0 1 12 5000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall256 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h11 : R 5 b f) (h12 : R 5 c f) (h13 : R 5 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 208 0 61 147 61 0 147156379 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 165 70 0 208 27 43 165139335 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 165 0 165 0 165 165000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 97 117 0 125 89 28 168718700 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 125 52 125 0 177 0 169189243 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 49 31 236 0 80 187 188039889 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall257 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h7 : R 1 b e) (h9 : R 4 d e) (h10 : R 1 a f) (h13 : R 4 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 5 0 9 5 0 9486832 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 6 0 9 4 2 10198039 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 7 10 0 7 10 0 11832159 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 4 3 0 6 1 5656854 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 2 1 5 3 5916079 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall258 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h8 : R 1 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 1 1 1 1 2449489 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall259 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h7 : R 1 b e) (h9 : R 4 d e) (h10 : R 2 a f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 11 5 11 0 15198684 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 6 0 16 3 3 13527749 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 13 13 0 13 13 0 18384776 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 5 1 0 6 0 3316624 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 3 8 0 11 10583005 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall260 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 5 0 10 5 0 10000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 5 0 10 5 0 10000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 10 1 10 0 11 10954451 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 5 5 0 10 0 8660254 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 12 4 0 15 1 10535653 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 5 0 10 5 10000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall261 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 5 0 10 5 0 10000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 5 0 10 5 0 10000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 10 1 10 0 11 10954451 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 10 0 5 10 0 10000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 12 4 0 15 1 10535653 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 5 5 0 10 0 8660254 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall262 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 15 9 0 15 9 0 16431676 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 23 0 9 15 8 1 18708286 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 14 6 15 0 20 20099751 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 14 0 8 14 0 14966629 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 21 9 0 24 6 20566963 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 8 1 9 9 13379088 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall263 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 3 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 1 0 5 1 0 3162277 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 1 3 0 4 3872983 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 3 0 2 3 0 3464101 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 2 0 4 1 3872983 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 0 2 1 2 0 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall264 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h9 : R 2 d e) (h13 : R 3 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 1 1 1 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 0 4 3 2 2 6000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 0 4 1 4 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 2 3 0 5 0 4582575 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall265 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 4 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 65 32 0 65 32 0 64498061 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 48 24 0 48 24 0 48000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 48 0 48 0 48 48000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 48 18 48 0 66 0 63498031 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 45 31 17 28 48 63490156 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 10 94 10 0 104 0 44497190 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall266 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h10 : R 1 a f) (h12 : R 2 c f) (h13 : R 3 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 77 64 0 77 64 0 99277389 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 24 0 2 22 2 0 9591663 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 23 24 23 0 47 40410394 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 59 28 0 64 23 5 59657354 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 55 32 55 0 87 80901174 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 64 0 87 0 64 23 83904707 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall267 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h6 : R 0 a e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 4 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 5 0 8 5 0 8944271 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 4 0 6 3 1 6855654 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 3 5 3 8 0 10148891 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 3 2 2 5 6000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 1 1 9 2 6244997 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall268 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 2 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 24 0 12 12 12 0 20784609 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 10 0 16 10 0 17888543 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 16 0 16 0 16 16000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 16 0 16 0 16 0 16000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 8 8 0 16 13856406 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 20 0 10 20 20000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall269 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h10 : R 5 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 3 2 2 1 4472135 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 1 2 1 0 3 2236067 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
