import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall0 (g : Table s a b c d e) (h2 : R 0 b c) (h7 : R 2 b e) (h8 : R 5 c e) : False := by
  have pos := g.pos
  have t1 := tangent g.second 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have w4 := g.fifth.ok
  have u4 := g.fifth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall1 (g : Table s a b c d e) (h2 : R 0 b c) (h4 : R 2 b d) (h8 : R 1 c e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t1 := tangent g.second 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall2 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall3 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 1 a e) (h7 : R 2 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall4 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall5 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 1 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t4 := tangent g.fifth 0 2 2 0 2 2 3098386 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall6 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 2 a e) (h7 : R 2 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 1 0 2 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall7 (g : Table s a b c d e) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 1 a e) (h8 : R 3 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1897366 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 1 1 1 2 2898275 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 2 0 2 0 2190890 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall8 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 1 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall9 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 0 a d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t3 := tangent g.fourth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
