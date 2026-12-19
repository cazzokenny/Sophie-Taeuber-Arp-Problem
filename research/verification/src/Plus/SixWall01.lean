import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall22 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 4 10 4 0 9797958 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 6 0 14 6 0 12961481 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 11 5 0 14 2 3 11445523 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 11 11 0 11 11 0 15556349 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 1 11 1 0 12 0 4795831 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall23 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 8 0 7 1 7 0 7937253 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 1 8 1 0 4123105 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 9 6 0 9 6 0 10392304 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 3 0 9 0 3 6708203 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 6 1 6 0 7 6928203 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall24 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h12 : R 2 c f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 6 0 3 3 3 0 5196152 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 0 6 6 6 0 10392304 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 8 0 4 8 0 8000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 6 0 8 6 9797958 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall25 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 2 2 10 4 0 9591663 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 4 0 12 4 0 9797958 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 14 0 4 12 2 2 10392304 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 8 0 11 0 8 10583005 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 3 4 3 7 0 9055385 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 8 0 7 8 10583005 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall26 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 1 d f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 68 0 20 48 20 0 48166378 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 68 21 0 68 21 0 53441556 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 82 0 30 68 14 16 68731361 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 21 61 0 82 0 61 79265377 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 30 23 0 30 23 0 37148351 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 30 30 59 1 59 30 79366239 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall27 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 6 1 15 7 0 14933184 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 7 0 16 7 0 14966629 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 17 0 5 16 1 4 13000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 16 0 24 0 16 22627416 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 5 11 0 16 0 15198684 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 7 7 22 1 13 16 24372115 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall28 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 0 c e) (h11 : R 1 b f) (h12 : R 4 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 22 0 6 16 6 0 15099668 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 22 16 0 22 16 0 26532998 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 22 15 0 22 15 0 25690465 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 16 6 0 22 0 6 15099668 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 15 1 1 16 0 7937253 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall29 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 1 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 6 0 8 5 1 9746794 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 1 0 7 0 1 3605551 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 7 1 6 7 1 10488088 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 5 2 0 7 0 4898979 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 0 1 6 1 3605551 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall30 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h12 : R 5 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 75 0 20 55 20 0 50990195 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 75 0 68 75 0 68 100995049 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 73 0 75 0 73 74973328 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 69 4 69 0 73 0 72890328 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 68 2 0 70 16613247 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall31 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h11 : R 1 b f) (h12 : R 5 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall32 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h11 : R 1 b f) (h12 : R 5 c f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 3 9 3 0 7937253 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 9 0 12 9 0 14696938 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 12 0 12 0 12 12000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 8 0 2 6 5291502 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 4 1 0 5 0 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 5 12 0 9 8 14142135 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall33 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 2 3 2 0 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 2 0 5 1 1 4358898 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 3 0 4 0 3 3872983 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 2 0 3 0 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 4 0 2 4 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall34 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 3 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 2 3 2 0 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 2 0 5 1 1 4358898 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 4 0 2 3464101 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 1 3 0 2 2 3316624 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall35 (g : Table s a b c d e f) (h2 : R 0 b c) (h8 : R 0 c e) (h11 : R 2 b f) (h12 : R 1 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 1 1 0 1 1 0 1414213 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall36 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h11 : R 2 b f) (h12 : R 2 c f) (h13 : R 1 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 5 0 1 4 1 0 3000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 5 5 5 0 8660254 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 11 0 2 10 1 1 6557438 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 7 0 11 0 7 10246950 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 7 7 0 7 7 9899494 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall37 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h8 : R 0 c e) (h11 : R 2 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 126 0 34 92 34 0 86092973 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 252 0 126 126 126 0 218238401 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 267 0 79 252 15 64 204843842 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 267 150 0 267 150 0 283019433 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 150 55 150 0 205 197484176 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall38 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 2 c f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 55 27 0 55 27 0 54497706 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 77 0 22 55 22 0 53888774 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 82 0 18 77 5 13 54101755 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 18 49 0 67 0 49 64536811 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 46 35 14 32 49 0 65665820 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 17 15 66 5 27 54 65038450 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall39 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h12 : R 4 c f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 2 2 2 4 0 5291502 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 0 4 0 4 0 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall40 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 2 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 9 0 8 1 8 0 8944271 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 11 6 2 9 8 0 13114877 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 5 0 11 0 5 9219544 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 4 1 0 5 0 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall41 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h11 : R 4 b f) (h12 : R 2 c f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 9 0 8 1 8 0 8944271 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 11 0 8 9 2 6 13114877 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 5 0 11 0 5 9219544 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 4 1 0 5 0 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall42 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h10 : R 2 a f) (h13 : R 1 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 6 3 6 0 8485281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 1 9 1 0 4358898 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 1 0 10 0 1 4358898 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 6 0 9 0 6 8485281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t5 := tangent g.sixth 0 6 6 0 6 6 8485281 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall43 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 2 a f) (h11 : R 1 b f) (h12 : R 2 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 0 5 4 5 0 8062257 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 4 0 9 3 1 8426149 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 0 2 8 0 2 5656854 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 4 0 8 0 4 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 4 7 0 4 7 7483314 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
