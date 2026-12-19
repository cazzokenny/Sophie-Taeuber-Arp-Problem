import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall20 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 0 c d) (h6 : R 5 a e) (h7 : R 4 b e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have w2 := g.third.ok
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall21 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 0 c d) (h7 : R 5 b e) (h8 : R 4 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall22 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 0 c d) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 2 2 2 0 3794733 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 2 0 4 0 2 3794733 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 3 0 1 2 2449489 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall23 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 1 0 2 0 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 2 0 1 2 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall24 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 2 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 2 2 1 1 3633180 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 1 0 2 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall25 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall26 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 2 b e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 4 0 4 0 4381780 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 1 4 4 1 4 7589466 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 0 2 4 0 2 4381780 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 1 1 1 2 2898275 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 0 4 0 4 4381780 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall27 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2190890 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall28 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 4 a e) (h7 : R 2 b e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 1 1 1 1 2683281 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have w3 := g.fourth.ok
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall29 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 3 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have w3 := g.fourth.ok
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R,Box.ok] at *
  omega
end Five
