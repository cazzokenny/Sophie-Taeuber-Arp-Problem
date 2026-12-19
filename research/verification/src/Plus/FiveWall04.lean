import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall40 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h5 : R 5 c d) (h6 : R 5 a e) (h7 : R 4 b e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 2 0 2 1 1 2898275 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2190890 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall41 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h5 : R 5 c d) (h7 : R 5 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2190890 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 1 0 1 1 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall42 (g : Table s a b c d e) (h2 : R 1 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 1 1 1 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall43 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 1 1 0 1897366 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 2 0 1 1 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall44 (g : Table s a b c d e) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 1 0 1 1549193 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 1 1 0 1549193 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1897366 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall45 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 1 0 3 1 0 2683281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 0 3 3 3 0 5692099 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 3 0 6 0 3 5692099 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 0 1 3 0 1 2683281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 4 0 4 4 6196773 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall46 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 4 0 8 4 0 8763560 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 16 0 8 8 8 0 15178932 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 16 0 16 0 16 17527121 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 4 0 8 4 0 8763560 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 8 16 0 16 8 23186202 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall47 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 5 b e) (h8 : R 4 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 5 6 5 0 10099504 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 5 11 0 5 11489125 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 3 5 1 5 3 3 8625543 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 5 5 0 5 5 0 7745966 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 5 0 8 5 9797958 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall48 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 2 0 1 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 0 2 3 2 0 4381780 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 6 0 5 2 4 7266360 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 2 5 0 5 2 7014271 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall49 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 2 0 2 3098386 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 0 2 1 1 2898275 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 3098386 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 2 2 0 4 0 3794733 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
