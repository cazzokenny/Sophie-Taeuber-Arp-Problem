import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall110 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 4 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 9 3 9 0 12727922 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 0 6 11 1 5 13099618 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 15 1 7 12 4 4 16935170 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 11 2 11 0 13 14071247 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 10 13 0 10 13 0 17663521 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall111 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 243 82 30 213 112 0 253452954 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 236 103 1 243 96 8 246626032 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 27 177 0 204 0 177 221504853 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 191 55 159 32 214 0 260308278 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 147 159 0 147 159 236844252 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall112 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 265 5 83 182 88 0 218406043 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 271 0 71 265 6 65 214791061 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 195 0 195 0 195 213611797 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 98 182 22 76 204 0 217715410 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 82 4 260 0 86 178 213530325 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall113 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 7 1 13 8 0 16358484 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 8 0 14 6 2 16248076 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 0 10 8 0 10 13856406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 13 0 14 3 10 17798876 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 10 2 10 0 12 0 12961481 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall114 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20 14 0 20 14 0 25922962 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 28 0 11 20 8 3 25737132 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 15 0 17 15 0 17 24738633 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 19 0 24 2 17 27342274 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 3 20 2 12 11 24273442 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall115 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 71 12 40 31 52 0 83311463 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 85 0 22 71 14 8 65213495 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 40 0 47 40 0 47 67171422 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 20 59 0 67 12 47 82682525 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 22 7 55 29 0 62 65241091 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall116 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 7 0 8 7 0 11593101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 7 1 5 2 6 8414273 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 0 8 0 7 1 8694826 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 10 3 3 8 5 12099586 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 3 1 7 4 8694826 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall117 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 2 1 1 1 2 2898275 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 0 2 1 2 0 3098386 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 3 1 1 2 2 3633180 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 1 1 2 1 3464101 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall118 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 10 0 8 10 0 13856406 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 15 0 12 3 12 16099689 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 1 14 0 14 1 16358484 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 10 2 10 1 11 13985706 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14 0 13 4 10 3 17798876 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall119 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 4 c e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 10 8 0 10 13856406 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 12 0 10 2 10 12961481 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 13 1 14 0 14 1 16358484 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 13 2 12 1 14 16248076 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14 3 10 4 13 0 17798876 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
