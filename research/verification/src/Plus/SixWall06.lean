import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall131 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h10 : R 1 a f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 23 3 5 18 8 0 18520259 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 19 7 0 19 7 0 16309506 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 16 6 0 19 3 3 14798648 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 12 0 16 0 12 15491933 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 11 10 4 7 14 17088007 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 14 7 14 0 21 0 19798989 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall132 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 2 0 4 2 0 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 0 2 4 0 2 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 1 4 0 3 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 2 0 4 2 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall133 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 1 d e) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 3 9 3 0 7937253 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 6 0 12 6 0 12000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 0 6 12 0 6 12000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 8 0 14 0 8 12649110 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 12 6 0 12 6 12000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 4 2 0 6 0 4472135 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall134 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h10 : R 1 a f) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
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
theorem wall135 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h9 : R 2 d e) (h13 : R 3 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 232 0 62 170 62 0 157873366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 71 86 0 78 79 7 115615742 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 66 5 0 71 0 5 26172504 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 218 0 154 218 0 154 259121593 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 240 0 154 86 154 224062491 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 152 88 152 0 240 0 223284571 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall136 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 64 23 5 59 28 0 59657354 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 64 27 0 64 27 0 58787753 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 36 32 6 64 4 34 64249513 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 57 2 26 59 0 28 57445626 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 59 32 0 59 32 61449165 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 23 59 23 0 82 0 56947344 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall137 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h10 : R 1 a f) (h12 : R 2 c f) (h13 : R 2 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 1 0 3 1 0 2449489 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 1 1 2 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall138 (g : Table s a b c d e f) (h6 : R 0 a e) (h9 : R 2 d e) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall139 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h11 : R 2 b f) (h12 : R 4 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 0 2 2 2 0 3464101 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 4 0 2 3464101 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 1 0 2 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 2 0 3 0 2 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall140 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 2 c e) (h10 : R 5 a f) (h11 : R 2 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 0 2 4 2 0 6 4472135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 0 13 0 13 0 13000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 17 3 4 13 7 0 14899664 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 12 5 0 17 0 5 12041594 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 3 1 0 4 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 6 7 0 13 11532562 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall141 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h11 : R 4 b f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 2 2 0 2 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 2 0 2 2 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 2 0 2 2 2828427 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall142 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 2 0 4 2 0 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 2 2 4 0 4 5291502 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 1 0 4 0 1 2645751 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 4 0 2 2 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 4 0 2 4 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall143 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h10 : R 1 a f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 84 5 21 63 26 0 62665780 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 77 0 27 50 27 0 58557663 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 61 23 0 77 7 16 57323642 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 20 41 0 61 0 41 57628118 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 34 35 34 0 69 59464274 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 42 27 42 0 69 0 63498031 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem unk2 (g : Table s a b c d e f) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 4 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 4 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 15 15 0 15 15 0 21213203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 18 0 2 16 2 0 8246211 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 19 14 1 18 15 0 23853720 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 13 6 0 19 0 6 13856406 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 17 0 2 15 2 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 15 2 0 17 0 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall144 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 887 423 10 877 433 0 876380054 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 887 443 0 887 443 0 886499858 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 28 0 14 14 14 24248711 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 64 0 40 28 36 61838499 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 911 20 847 64 867 928582252 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 867 0 867 0 867 0 867000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall145 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 4 0 8 4 0 8000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 4 0 8 4 0 8000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 4 0 3 1 3 3872983 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 4 0 4 2 5291502 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 10 0 5 10 0 10000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 4 0 8 4 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall146 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 2 0 1 1 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall147 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall148 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 1 8 1 0 4123105 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 14 0 9 5 9 13076696 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 12 6 0 14 4 12806248 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 11 1 0 12 0 4795831 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 11 6 0 11 6 11489125 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall149 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 7 0 11 7 0 12409673 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 7 0 11 5 2 12247448 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 2 12 2 0 14 0 7211102 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 9 12 0 9 12 0 14696938 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 14 1 1 14 1 7615773 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall152 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 8 0 8 8 0 11313708 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 0 8 8 8 0 13856406 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 6 0 6 0 6 6000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 6 0 3 6 0 6000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 14 0 7 14 0 14000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 8 0 8 8 11313708 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall153 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h9 : R 1 d e) (h10 : R 1 a f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 9 0 12 9 0 14696938 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 13 0 1 12 1 0 5000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 0 13 0 13 0 13 13000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 10 3 0 13 0 8306623 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 0 13 0 9 4 12369316 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
