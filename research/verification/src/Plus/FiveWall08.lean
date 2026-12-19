import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall80 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 1 2 1 1 3464101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 2 0 2 0 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 3 0 2 1 2 3098386 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 2 0 2 2 3098386 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall81 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h5 : R 5 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall82 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h8 : R 3 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 8 0 12 8 0 15178932 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 8 0 4 4 4 7589466 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 16 0 16 8 8 8 23186202 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 8 8 8 0 16 15178932 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 0 16 0 8 8 15178932 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall83 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2449489 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 2 1 1 1 2 2898275 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 3 0 2 1 2 3098386 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 1 0 3 1 2683281 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall84 (g : Table s a b c d e) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 1 2 0 1 2 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 1 1 0 2 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 2 0 2 1 2898275 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall85 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 2 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 0 3 1 0 3 2683281 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 1 2 0 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 2 1 1 1 2898275 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall86 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 19 6 3 16 9 0 19989997 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 30 0 13 19 11 2 28121166 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 24 0 28 0 24 30357865 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 11 4 8 3 12 0 15491933 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 18 21 0 18 21 30119760 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall87 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 3 0 2 3098386 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 1 1 2 0 2898275 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 4 0 2 2 3794733 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall88 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 18 0 11 7 11 0 18165902 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 23 0 6 19 4 2 17663521 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 21 0 26 0 21 27949955 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 18 11 10 8 21 0 28057084 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 3 25 13 1 27 30476220 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall89 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 2 2 0 3794733 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 2 1 1 2898275 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 4 0 2 2 2 3794733 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 3 0 3 3 4647580 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
