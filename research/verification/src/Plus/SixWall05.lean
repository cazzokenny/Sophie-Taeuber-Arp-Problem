import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall110 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h10 : R 4 a f) (h11 : R 5 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 4 4 4 0 6928203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 4 8 0 4 8000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 0 6 0 5 1 5916079 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 0 5 0 1 3000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 6 0 8 0 6 7745966 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 9 4 0 9 4 8485281 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall111 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h12 : R 4 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 7 8 0 7 10583005 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 1 8 1 0 4123105 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 18 0 18 0 18 0 18000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 17 1 7 18 0 8 16941074 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 24 1 24 0 25 24979991 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 15 18 7 8 25 0 26476404 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall112 (g : Table s a b c d e f) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h11 : R 5 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 5 0 9 5 0 9 9486832 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 0 7 0 5 2 6708203 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 0 5 5 0 5 7071067 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 2 10 5 0 12 10770329 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 9 1 0 10 4358898 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem unk1 (g : Table s a b c d e f) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 201 0 100 201 0 100 200499376 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 201 0 100 201 0 100 200499376 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 201 0 196 201 0 196 280699127 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 147 54 0 201 0 54 137083915 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 5 0 201 0 5 196 44553338 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall113 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h10 : R 1 a f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 218 41 37 181 78 0 180662669 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 200 60 0 200 60 0 154919333 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 168 60 0 200 28 32 151578362 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 39 129 0 168 0 129 163410525 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 138 106 18 120 124 184119526 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 124 46 124 0 170 0 163658180 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall114 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h11 : R 2 b f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 15427 0 4511 10916 4511 0 10901067516 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 28174 0 12747 15427 12747 0 23575028038 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12671 16691 0 28174 1188 15503 26460564223 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8966 3705 0 12671 0 3705 8953495686 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2400 14291 2400 0 16691 0 8623038907 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 14291 12747 0 14291 12747 19087554950 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall115 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h8 : R 1 c e) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 66 0 40 26 40 0 60663003 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 80 0 22 61 19 3 56204981 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 65 15 6 80 0 21 55991070 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 33 32 0 65 0 32 56000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 25 61 20 5 81 0 60415229 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 34 34 34 0 68 58889727 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall116 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h11 : R 4 b f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 0 3 3 3 0 5196152 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 3 0 6 0 3 5196152 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 3 0 1 2236067 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 1 0 3 0 2236067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 3 3 0 3 3 4242640 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall117 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 2 d e) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 70 0 20 50 20 0 48989794 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 70 22 0 70 22 0 55497747 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 57 23 0 70 10 13 55235857 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 24 33 20 57 0 53 70377553 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 59 26 0 65 20 57827329 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 14 65 14 0 79 0 44899888 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall118 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h8 : R 1 c e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 3 1 8 4 0 8426149 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 3 0 7 3 0 6480740 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 3 0 7 1 2 6164414 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 0 4 5 0 4 6324555 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 5 4 2 3 6 7483314 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 4 6 0 6 4 8246211 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall119 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h8 : R 1 c e) (h9 : R 2 d e) (h13 : R 3 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 3 9 3 0 7937253 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 1 4 1 0 3000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 8 0 5 3 5 7416198 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 0 8 10 0 8 12649110 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 16 0 8 8 8 13856406 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 10 6 10 0 16 0 14832396 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall120 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 2 0 5 2 0 4472135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 0 5 0 1 3000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 2 3 0 5 4582575 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 5 0 5 0 5000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall121 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 0 a e) (h8 : R 1 c e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 3 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 2 0 4 2 0 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 1 2 0 3 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 3 0 1 2236067 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 2 2 2 4 5291502 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 0 4 0 3 1 3872983 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall122 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 6 0 9 6 0 10392304 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 0 5 8 4 1 10198039 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 2 2 12 0 4 9591663 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 10 0 5 10 0 5 10000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 11 4 1 10 5 10440306 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 5 2 6 7 10392304 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall123 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 1 b e) (h11 : R 5 b f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 95 0 28 67 28 0 67349832 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 52 43 8 95 0 51 88549421 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 47 6 1 52 1 6 26551836 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 47 0 57 47 0 57 73198360 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 40 19 0 43 16 40311288 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 10 0 67 0 10 57 35213633 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall124 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h9 : R 3 d e) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 2 7 2 0 5656854 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 5 0 9 5 0 9486832 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 10 0 9 1 9 9949874 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 4 8 0 4 8000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 8 8 0 16 0 13856406 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 16 3 1 15 4 11269427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall125 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 8 0 16 8 0 16000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 8 0 16 8 0 16000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 8 0 16 0 8 13856406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 20 0 10 20 0 10 20000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 12 12 12 0 24 0 20784609 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 16 10 0 16 10 17888543 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall126 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 614 242 33 581 275 0 580181868 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 692 231 78 614 309 0 649285761 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 286 425 0 692 19 406 650664275 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 587 215 0 802 0 215 546475068 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 516 39 516 0 555 0 553628033 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 343 594 0 343 594 638344734 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall127 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 128 90 0 128 90 0 151789327 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 200 0 88 128 72 16 173251262 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 130 70 0 200 0 70 151986841 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 199 38 44 236 1 81 193450252 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 107 107 107 0 214 0 185329436 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 144 78 54 90 132 187349939 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall128 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 2 a f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 21 0 14 7 14 0 19798989 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 22 0 1 21 1 0 6557438 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 22 0 22 0 22 22000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 1 0 4 0 1 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 18 4 0 22 0 12649110 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 18 14 0 18 14 22449944 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall129 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 76 0 54 22 54 0 72746133 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 61 0 17 49 12 5 43931765 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 38 23 0 61 0 23 47717921 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 62 23 0 85 0 23 58146367 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 47 48 20 27 68 0 77408009 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 45 26 45 0 71 66068146 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall130 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h11 : R 5 b f) (h12 : R 5 c f) (h13 : R 5 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 786 0 230 556 230 0 555571777 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 657 229 0 786 100 129 585958189 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 292 365 0 657 0 365 588544815 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 344 339 0 683 0 339 590044913 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 391 251 391 0 642 0 590900160 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 211 48 833 0 259 622 622071539 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
