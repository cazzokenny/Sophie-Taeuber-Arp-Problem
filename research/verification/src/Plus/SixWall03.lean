import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall66 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 8 4 8 0 11313708 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 0 5 12 4 1 12000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 1 0 8 0 1 3872983 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 4 0 7 0 4 6324555 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 12 0 8 12 0 13856406 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 5 8 0 13 12000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall67 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 1 c e) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 652 0 324 328 324 0 563489130 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 857 0 204 653 204 0 555013513 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 609 218 0 795 32 186 558591084 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 255 405 0 660 0 405 608748716 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 342 343 280 62 623 0 589688053 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 51 201 607 252 0 808 605665749 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall68 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 5 4 5 0 8062257 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 2 3 9 0 5 9273618 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 3 0 10 0 3 7141428 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 2 0 7 0 2 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 1 0 3 0 2236067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 5 5 0 8 2 8426149 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall69 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 1 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 2 4 0 2 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 4 0 2 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 0 2 0 1 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 2 2 4 0 4 2 5291502 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall70 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h11 : R 5 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 22 0 6 16 6 0 15099668 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 22 0 15 22 0 15 25690465 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 22 0 16 22 0 16 26532998 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 16 6 0 22 0 6 15099668 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 15 1 1 16 7937253 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall71 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 5 b f) (h12 : R 2 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 4 8 0 4 8000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 4 8 1 3 8426149 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 5 0 9 0 5 8062257 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 2 0 5 2 4472135 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 6 0 2 4 4472135 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall72 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h12 : R 4 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 2 3 2 0 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 14 0 7 7 7 0 12124355 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 14 0 14 0 14 14000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 7 7 0 14 0 12124355 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 14 0 7 14 14000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall73 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 2 d e) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 186 0 50 136 50 0 126885775 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 212 0 26 186 26 0 101725119 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 196 84 0 212 68 16 188042548 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 91 105 94 196 0 199 258810741 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 29 55 124 0 84 95 141389532 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 105 124 0 105 124 161369142 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall74 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 2 d e) (h13 : R 1 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 2 7 2 0 5656854 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 3 0 9 2 1 7280109 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 6 3 8 0 9 10392304 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 6 0 5 3 3 7141428 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 1 5 0 6 0 5916079 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall75 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h11 : R 1 b f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 931 0 272 659 272 0 657632116 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 931 377 0 931 377 0 837838886 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 385 21 26 380 26 21 192475972 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 42 343 0 385 0 343 382702234 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 552 82 552 0 634 628674796 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 634 86 634 0 720 0 714845437 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall76 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 2 0 4 2 0 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 2 0 4 2 0 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 0 2 0 1 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 2 4 0 4 2 5291502 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall77 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 6 0 14 6 0 12961481 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 5 0 9 2 3 9000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 0 5 10 0 5 10000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 11 1 5 7 5 10862780 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 7 4 0 11 0 8485281 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall78 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h11 : R 1 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 8 0 14 8 0 14966629 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 0 4 8 0 4 8000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 5 8 0 5 8944271 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 13 0 6 8 5 11445523 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 4 0 8 4 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall79 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 3 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 62 41 0 62 41 0 71302173 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 51 41 0 62 30 11 70448562 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 38 1 0 39 0 1 8774964 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 38 0 38 38 0 38 53740115 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 13 89 0 51 51 38 87372764 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 39 52 30 9 82 0 74135011 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall80 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h11 : R 1 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 3 0 4 3 0 4898979 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 3 0 4 3 0 4898979 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 1 0 4 0 1 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 1 0 3 0 2236067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have w5 := g.sixth.ok
  have u5 := g.sixth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall81 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 6 1 15 7 0 14933184 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 24 0 8 16 8 0 17888543 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 14 12 0 24 2 10 21817424 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 14 0 9 14 0 9 15874507 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 5 11 0 7 9 12247448 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 11 19 0 11 19 20445048 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall82 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 59 46 0 59 46 0 73674961 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 96 0 43 59 37 6 82987950 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 29 1 0 30 0 1 7681145 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 29 0 29 29 0 29 41012193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 37 88 0 66 59 29 103802697 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 59 30 13 46 43 70035705 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall83 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 0 b e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 4 b f) (h12 : R 2 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 0 5 0 2 3 2 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 10 0 10 0 10000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 0 5 7 0 5 8366600 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 0 3 7 0 3 6480740 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 0 5 5 5 8660254 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall84 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h9 : R 2 d e) (h11 : R 5 b f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 0 2 0 1 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall85 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 3 2 3 0 4582575 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 2 0 5 2 0 4472135 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 2 0 5 0 2 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 3 0 1 2236067 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 4 0 2 4 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall86 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 2 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 5 4 5 0 8062257 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 5 0 9 3 2 9273618 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 1 0 7 0 1 3605551 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 0 4 6 0 4 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 4 0 5 0 4 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 10 0 5 5 8660254 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall87 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 794 0 445 349 445 0 713186511 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 704 90 292 794 0 382 773638158 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 671 319 0 704 286 33 669375081 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 474 196 0 670 0 196 473522966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 93 226 93 0 319 0 225133293 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 731 382 0 731 382 747317870 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
