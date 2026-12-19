import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall225 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 3 0 2 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 3 1 0 3 2449489 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall226 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h9 : R 2 d e) (h10 : R 2 a f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 15 0 10 5 10 0 14142135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 3 0 11 2 1 8062257 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 9 0 10 0 9 9949874 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 1 8 0 9 0 8944271 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 13 4 4 9 8 13856406 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 4 6 0 10 9165151 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall227 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 2 0 2 1 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall228 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) (h10 : R 4 a f) (h11 : R 5 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall229 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h10 : R 5 a f) (h12 : R 1 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 68 0 74 68 0 74 100319489 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 70 0 2 68 2 0 16613247 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 74 0 70 4 70 73891812 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 54 20 0 74 0 20 50596442 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 74 0 74 0 74 0 74000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall230 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h10 : R 5 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 10 10 0 10 14142135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 5 0 10 0 5 8660254 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 0 5 5 0 5 7071067 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 2 0 5 0 2 4000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 5 0 10 0 5 5 8660254 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall231 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h10 : R 5 a f) (h11 : R 2 b f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 13 10 0 13 16124515 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 0 5 10 3 2 11000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 11 0 13 0 11 12845232 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 9 2 9 0 11 0 10816653 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 1 13 1 0 14 5196152 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall232 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 2 2 1 1 3316624 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 3 0 2 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall233 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 8 8 0 8 11313708 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 0 12 8 6 6 17320508 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 9 0 14 0 9 13076696 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 4 0 5 0 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 9 4 0 9 4 8485281 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 8 4 1 12 10198039 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall234 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h9 : R 2 d e) (h11 : R 5 b f) (h12 : R 1 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 28 0 7 21 7 0 18520259 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 14 0 28 0 14 24248711 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 17 0 14 3 14 16733200 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have w3 := g.fourth.ok
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 14 7 0 14 7 14000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 17 0 21 0 17 4 20615528 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall235 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 2 d e) (h11 : R 5 b f) (h12 : R 3 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 3 0 2 1 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 7 0 3 4 3 5744562 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 4 1 4 0 4898979 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall236 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h12 : R 1 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall237 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 3 d e) (h10 : R 1 a f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1290 1235 0 1290 1235 0 1785021008 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1498 0 208 1290 208 0 761514280 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1566 0 1498 68 1498 1564522930 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2505 279 1301 1217 1567 13 2502820409 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1217 675 1217 0 1892 0 1767495120 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1893 643 658 1235 1301 2119580618 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall238 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 18 11 0 18 11 0 19899748 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 8 0 14 7 1 14933184 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 10 7 13 0 17 18493242 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 14 10 0 14 10 0 16733200 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14 10 10 4 20 0 21447610 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 20 6 1 19 7 16703293 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall239 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 3 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 67 48 0 67 48 0 80199750 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 30 27 0 38 19 8 44586993 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 11 45 0 56 0 45 54909015 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 59 45 0 59 45 0 72869746 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 59 29 30 29 59 0 77858846 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 26 59 16 10 75 0 60365553 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall240 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 13 0 16 13 0 20396078 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 7 0 16 6 1 14933184 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 14 0 15 0 14 14966629 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 22 7 7 15 14 0 23811761 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 15 7 0 15 7 0 14491376 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 15 0 20 2 13 7 20760539 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall241 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 3 0 2 1 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall242 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 1 1 2 0 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall243 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 3 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 1 1 1 2 0 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall244 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 2 a f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 0 8 5 8 0 12000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 6 0 13 4 2 12328828 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 9 0 11 0 9 10816653 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 2 0 6 0 2 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 0 6 0 6 0 6000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 9 14 0 9 14 15874507 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall245 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 2 a f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 3 0 2 1 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall246 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 2 a f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 672 0 426 246 426 0 625354299 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 556 322 0 671 207 115 647224072 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 75 481 0 556 0 481 550918324 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 708 312 169 539 481 0 807796385 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 539 218 104 435 322 0 579913786 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 435 0 595 435 0 595 719478978 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
