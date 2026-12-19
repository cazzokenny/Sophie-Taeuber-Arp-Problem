import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall369 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h12 : R 1 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 4 1 4 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 1 1 5 0 2 4358898 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 4 0 4 2 2 5291502 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 2 2 0 2 2 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 4 0 4 4 5656854 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall370 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 1 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 5 5 0 8660254 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 5 0 10 0 5 8660254 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 5 0 5 5 0 7071067 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 3 2 0 5 0 4000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 5 0 5 5 7071067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 5 0 5 5 7071067 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall371 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 3 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 5 5 0 8660254 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 0 5 6 0 5 7745966 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 11 0 7 8 3 12041594 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 7 4 6 11 0 14282856 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 5 4 4 9 11313708 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 0 14 7 0 14 14000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall372 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 3 b f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 10 4 10 0 13416407 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 6 3 20 0 9 18000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 11 0 14 7 4 17088007 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 8 3 0 11 0 7549834 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 21 9 14 8 22 28548204 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 20 0 24 6 14 10 27640549 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall373 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 4 a f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 89 0 61 28 61 0 84480767 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 62 5 13 67 0 18 48856934 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 25 50 0 30 45 5 54543560 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 32 50 0 32 50 0 56568542 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 45 54 22 23 76 79724525 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 61 0 36 25 36 55641710 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall374 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h11 : R 4 b f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 1 1 1 2645751 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 1 1 2 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall375 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h10 : R 5 a f) (h12 : R 5 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 86 0 27 65 21 6 64830548 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 74 0 26 74 0 26 62032249 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 56 0 56 0 56 56000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 26 58 8 18 66 0 58034472 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 48 26 12 36 38 59194594 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 38 10 62 0 48 24 67141641 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall376 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h10 : R 5 a f) (h12 : R 5 c f) (h13 : R 5 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 87 0 28 67 20 8 66873013 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 73 0 24 73 0 24 59194594 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 56 0 56 0 56 56000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 17 56 8 17 56 8 55425625 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 49 24 14 35 38 59396969 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 49 0 72 0 49 23 68227560 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall378 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 5 c e) (h10 : R 2 a f) (h11 : R 1 b f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 8 8 8 0 13856406 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 8 0 16 0 8 13856406 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 6 0 8 0 6 7745966 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 4 2 0 6 0 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 0 14 0 4 10 9797958 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 8 0 8 8 11313708 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall379 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h10 : R 4 a f) (h11 : R 3 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 8 3 8 0 10583005 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 1 2 15 0 3 9433981 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 9 0 9 0 9 9000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 9 0 5 9 0 9486832 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 0 14 2 3 11 11445523 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 6 8 0 8 6 2 11135528 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall380 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 5 c e) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 680 0 416 264 416 0 626660992 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 825 31 194 631 225 0 577593282 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 33 551 0 584 0 551 583066891 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 308 551 0 308 551 0 582594198 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 260 0 837 50 210 627 625411864 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 67 641 1 352 356 286 609471082 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall381 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 5 c e) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 4 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 68 0 41 27 41 0 62409935 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 83 3 20 63 23 0 58463663 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 55 0 52 6 49 57610762 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 31 55 0 31 55 0 58395205 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 26 0 84 5 21 63 62665780 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 70 0 35 35 35 60621778 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall382 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h10 : R 5 a f) (h11 : R 3 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 8 7 0 8 10583005 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 0 3 14 0 3 9165151 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 9 0 9 0 9 9000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 9 0 5 9 0 9486832 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 0 14 2 3 11 11445523 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 0 8 3 6 2 10392304 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall383 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h8 : R 5 c e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 527 0 366 527 0 366 621099025 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 780 35 255 525 290 0 622394569 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 35 587 0 622 0 587 621014492 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 328 587 0 328 587 0 620541698 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 258 0 879 2 256 623 622918935 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 170 290 366 96 364 292 622032153 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall384 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h7 : R 5 b e) (h8 : R 5 c e) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 5 0 14 2 3 11445523 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 10 1 3 11 0 9327379 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 0 11 0 3 8 7549834 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 11 2 0 13 0 6928203 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall385 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 0 b e) (h9 : R 2 d e) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 2 2 11 4 0 10000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 0 5 13 0 5 11401754 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 11 0 5 7 4 9695359 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 1 10 0 11 0 10954451 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 10 2 8 2 10 11661903 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 5 0 7 5 8366600 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall386 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 5 d e) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 13 4 1 12 5 0 11357816 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 0 4 13 0 4 10198039 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 9 0 4 6 3 7937253 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 9 2 9 0 11 10816653 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 2 11 0 13 0 12845232 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 4 0 6 4 6928203 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall387 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 0 b e) (h9 : R 2 d e) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 5 0 12 5 0 10954451 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 5 0 12 5 0 10954451 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 8 0 7 1 7 7937253 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 10 0 8 2 9797958 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 5 10 5 5 10 15811388 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 10 0 5 10 10000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall388 (g : Table s a b c d e f) (h0 : R 0 a b) (h6 : R 1 a e) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 515 395 0 515 395 0 637847944 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 601 0 86 515 86 0 309799935 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 176 0 601 0 176 425 424942349 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 493 502 493 0 995 0 859081486 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 995 1 601 395 601 915413567 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 144 349 144 0 493 348206835 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall389 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 5 0 5 5 0 7071067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 5 5 3 2 8426149 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 4 0 5 0 4 4898979 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 4 4 3 8 0 9797958 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 4 0 4 4 5656854 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 2 3 5 5 8426149 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall390 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 4 d e) (h11 : R 2 b f) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 4 0 8 4 0 8000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 3 2 8 5 0 9797958 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 10 0 10 0 10 10000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 2 6 0 8 0 7745966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 15 2 0 17 0 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 8 0 7 8 10583005 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall391 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 4 d e) (h11 : R 2 b f) (h13 : R 3 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 138 0 40 98 40 0 97159662 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 209 49 71 138 120 0 212412334 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 213 0 208 5 208 212941306 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 88 75 0 88 75 0 114891252 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 31 234 31 2 263 2 128549601 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 88 71 159 0 159 71 206925107 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
