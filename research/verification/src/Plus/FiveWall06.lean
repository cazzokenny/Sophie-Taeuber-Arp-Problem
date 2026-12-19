import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall60 (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 4 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 2 1 1 2898275 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 3 0 1 3 0 2683281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 1 1 2 0 2898275 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall61 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 3 0 2 3 0 3794733 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 2 2 0 4 0 3794733 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall62 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 2 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 2 1 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 1 0 2 0 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 2 0 1 2 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall63 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 1 2 0 2 2898275 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 2 0 2 2 3098386 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall64 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 1 0 3 1 0 2683281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 1 1 1 2 2898275 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 1 2 0 3 0 3098386 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall65 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h6 : R 1 a e) (h8 : R 2 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 1 1 1 2 2898275 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall66 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 1 1 1 1 2683281 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 1 1 1 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 0 2 1 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall67 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 62 54 0 62 54 0 89639277 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 53 0 33 39 14 19 62947597 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 53 0 38 53 0 38 69524096 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 78 20 23 61 37 89391274 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 61 27 7 54 34 70134157 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall68 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 2 0 2 1 1 2898275 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 2 0 1 2 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall69 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 2 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 1 1 1 2898275 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 1 1 1 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 2 0 1 2 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
