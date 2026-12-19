import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall154 (g : Table s a b c d e f) (h0 : R 0 a b) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 5 b f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 14 0 12 14 0 18330302 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 12 2 12 0 14 13856406 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 7 7 0 14 0 7 12124355 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 5 2 0 7 0 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 14 0 14 0 14 0 14000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall155 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 21 0 12 9 12 0 18973665 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 19 10 0 21 8 2 20396078 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 16 0 19 0 16 18761663 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 14 2 0 16 0 7745966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 6 8 0 14 0 12649110 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 10 20 0 10 20 20000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall156 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h10 : R 2 a f) (h13 : R 1 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1996 0 1461 535 1461 0 1922964118 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2195 48 246 1997 246 48 1120742610 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 44 2151 0 2195 0 2151 2194558953 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 302 1849 302 0 2151 0 1099090533 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 247 102 0 349 0 102 246560337 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 349 1501 1809 1 1849 1461 2564214889 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall157 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 23 0 12 11 12 0 20199009 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 18 12 0 23 7 5 22956480 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 14 0 18 0 14 17549928 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 13 1 0 14 0 5196152 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 9 13 0 9 13 0 15297058 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 9 3 21 0 12 12 20566963 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall158 (g : Table s a b c d e f) (h0 : R 0 a b) (h7 : R 0 b e) (h10 : R 2 a f) (h11 : R 1 b f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t4 := tangent g.fifth 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall159 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 70 0 37 33 37 0 61733297 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 88 0 18 70 18 0 53329166 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 74 0 68 6 68 73756355 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 17 47 0 20 44 3 43255057 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 25 22 25 0 47 0 41533119 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 35 75 5 30 80 74665922 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall160 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 19 0 12 7 12 0 17663521 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 24 0 7 19 5 2 17635192 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 24 0 24 0 24 24000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 7 1 0 8 0 3872983 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 7 0 7 7 0 9899494 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 9 26 0 16 19 27982137 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall161 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 2 b f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 0 3 3 3 0 5196152 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 0 6 6 6 0 10392304 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 5 0 5 0 5 5000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 5 0 2 5 0 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 9 0 5 9 0 9486832 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 5 4 0 9 7483314 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall162 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 2 a f) (h12 : R 3 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 6 3 6 0 8485281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 1 9 1 0 4358898 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 21 0 16 5 16 20396078 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 24 0 10 21 3 21702534 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 15 9 15 0 24 0 22248595 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 16 0 21 16 0 21 25922962 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall163 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 4 a f) (h11 : R 4 b f) (h12 : R 2 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 6 2 6 0 7745966 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 1 2 8 3 0 7483314 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 5 5 10 0 10 13228756 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 4 1 0 5 0 3000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 9 0 5 4 5 8062257 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall164 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 0 b e) (h10 : R 5 a f) (h11 : R 1 b f) (h13 : R 1 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 4 9 0 4 8485281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 4 0 9 4 0 8485281 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 3 0 1 2 1 2236067 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 6 0 3 3 3 5196152 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 6 0 6 0 6 6000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 10 0 10 0 10 0 10000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall166 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h10 : R 5 a f) (h11 : R 1 b f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 1 0 1 1414213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall167 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 5 a f) (h11 : R 2 b f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 10 9 0 10 13416407 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 4 9 2 2 9165151 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 10 0 11 0 10 10954451 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have w3 := g.fourth.ok
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 2 7 0 9 0 8774964 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 10 1 0 11 4582575 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall168 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 5 a f) (h11 : R 2 b f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 10 10 0 10 14142135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 0 10 10 5 5 16583123 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 7 0 14 0 7 12124355 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 5 2 0 7 0 4898979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 5 0 5 5 0 7071067 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 5 0 10 5 0 10 10000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall169 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h10 : R 5 a f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 18 0 18 18 0 18 25455844 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 20 0 2 18 2 0 8717797 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 20 0 20 0 20 20000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 20 0 20 0 20 0 20000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 18 2 2 20 12489995 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall170 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h10 : R 5 a f) (h11 : R 2 b f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 8 7 0 8 10583005 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 7 7 3 4 11445523 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 6 0 10 0 6 9165151 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 6 0 3 6 0 6000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 3 0 8 2 1 7 6855654 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall171 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 2 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 7 9 0 7 11224972 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 15 1 6 9 7 0 13190905 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 7 9 15 0 16 20760539 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 6 1 0 7 0 3605551 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 4 2 0 6 0 4472135 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 7 2 5 9 11045361 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall172 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h9 : R 1 d e) (h11 : R 5 b f) (h12 : R 1 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 4 10 0 4 8944271 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 7 0 5 2 5 6708203 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 5 0 5 0 5 5000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 4 1 0 5 0 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 0 9 0 7 2 8774964 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall173 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 1 d e) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 64 0 17 47 17 0 43439613 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 64 0 51 64 0 51 80796039 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 63 25 64 0 88 85410772 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 31 63 0 31 63 0 62497999 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 17 46 17 0 63 0 43046486 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 31 0 51 6 25 26 50368641 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall174 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h9 : R 1 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 2 c f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 5 10 0 5 10000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 5 10 0 5 10000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 6 10 6 1 15 13674794 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 10 0 4 10 0 8944271 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 7 3 0 10 0 7141428 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 10 0 4 10 8944271 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall175 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h9 : R 1 d e) (h12 : R 2 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 0 2 4 2 0 4472135 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 0 1 6 1 0 3605551 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 4 6 0 4 6 6928203 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 11 0 7 4 7 10246950 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 8 3 0 11 0 7549834 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 0 7 0 1 6 3605551 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall176 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 2 d e) (h11 : R 1 b f) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 2 0 7 2 0 5291502 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 9 0 7 2 7 8774964 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 5 6 0 9 2 9591663 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 5 1 0 6 3316624 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 5 0 7 5 8366600 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
