import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall177 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h11 : R 1 b f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 91 0 27 64 27 0 64691575 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 91 38 0 91 38 0 83162491 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 37 0 32 5 32 36660605 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 37 2 2 37 2 17435595 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 59 8 59 0 67 66520673 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 67 8 67 0 75 0 74572112 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall178 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 9 0 14 9 0 15874507 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 7 0 7 0 7 7000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 0 7 3 7 0 9539392 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 14 0 7 7 7 12124355 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 7 2 1 9 0 7071067 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall179 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 3 0 2 1 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall180 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 2 2 0 3464101 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 0 2 2 2 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 1 1 2 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall181 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 4 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 11 0 9 11 0 14071247 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 2 2 9 4 0 9165151 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have w2 := g.third.ok
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 10 0 8 2 9797958 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 10 0 11 0 10 10954451 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 12 0 1 11 1 4795831 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall182 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h11 : R 1 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall183 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 2 2 2 0 3464101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 1 4 1 0 3000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 1 0 2 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 4 0 2 4 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall184 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 2 d e) (h10 : R 2 a f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 5 3 5 0 7416198 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 1 8 1 0 4123105 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 9 0 9 0 9 9000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 0 5 0 4 1 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 0 5 0 5 5000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 1 9 1 5 5 9695359 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall185 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 3 2 3 0 4582575 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 0 1 5 1 0 3316624 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 0 3 0 3 0 3000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 0 3 2 3 4582575 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 2 0 3 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall186 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 0 4 2 4 0 5656854 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 0 1 6 1 0 3605551 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 11 0 9 2 9 10816653 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 11 0 14 0 11 3 13674794 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 5 9 7 0 14 13076696 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 0 13 9 0 13 15297058 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall187 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h8 : R 2 c e) (h11 : R 1 b f) (h13 : R 1 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 3 8 3 0 7549834 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 3 0 11 3 0 8124038 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 9 3 7 2 10 11445523 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 11 0 4 9 2 9165151 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 11 4 0 12 3 9746794 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 12 2 0 14 0 7211102 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall188 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 3 0 8 3 0 6928203 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 3 8 3 1 10 8831760 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 5 0 4 5 0 6324555 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 3 5 0 8 7416198 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 2 7 0 6 3 8246211 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall189 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 2 c e) (h9 : R 4 d e) (h11 : R 1 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 1 0 3 1 0 2449489 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 4 3 0 7 5744562 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 0 4 0 4 0 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall190 (g : Table s a b c d e f) (h0 : R 0 a b) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 3 0 2 1 2 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 0 9 0 3 6 6708203 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 3 6 0 9 0 8485281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 9 0 9 0 9 9000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 0 11 4 5 6 13152946 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall192 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 28 26 0 28 26 0 38157568 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 32 0 3 29 3 0 13527749 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 25 0 85 0 25 60 60207972 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 52 33 52 0 85 0 78332624 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 85 0 85 0 85 85000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 53 0 78 27 26 52 87132083 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall193 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 4 0 6 4 0 6928203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 5 6 5 0 9219544 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 4 0 1 3 2645751 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 10 0 6 10 0 10954451 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 4 0 5 0 4 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 3 2 4 5 7483314 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall194 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 4 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 54 42 0 54 42 0 67349832 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 85 12 31 54 43 0 79680612 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 18 0 68 0 18 50 46086874 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 18 50 18 0 68 0 46086874 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 17 68 0 85 0 68 83282651 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 43 0 1 42 1 9219544 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall195 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h8 : R 2 c e) (h10 : R 2 a f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 732 0 634 98 634 0 725410228 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 745 0 12 733 12 0 133176574 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 200 0 745 0 200 545 507937003 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 745 0 745 0 745 745000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 745 634 0 745 634 971936211 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall196 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 1 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 8 8 8 0 13856406 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 4 0 16 3 1 11269427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 0 9 5 0 9 9486832 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 7 2 0 9 0 5656854 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 9 0 10 0 9 9949874 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 8 0 4 8 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall197 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 35 0 20 15 20 0 31622776 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 45 0 10 35 10 0 28284271 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 22 0 83 0 22 61 56284989 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 48 35 48 0 83 0 75259550 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 83 0 83 0 83 83000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 39 0 78 39 0 78 78000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall198 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 5 3 5 0 7416198 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 3 8 2 1 7483314 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 5 0 1 4 3000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 10 0 5 10 0 10000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 0 5 0 5 5000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 3 5 0 8 7416198 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall201 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 2 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 11 16 0 11 18761663 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 3 8 16 0 11 18520259 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 0 25 13 0 25 25495097 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 9 3 0 12 0 7937253 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 12 0 12 0 12 12000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 12 0 22 3 9 13 21142374 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
