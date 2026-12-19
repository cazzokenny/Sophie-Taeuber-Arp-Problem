import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall100 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 5 0 9 5 0 10392304 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 5 0 8 3 2 9549869 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 6 0 6 6 0 6 9295160 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 9 3 1 10 2 9979979 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 10 4 0 10 4 9797958 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall101 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 196 137 0 196 137 0 253859803 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 106 147 0 184 69 78 240029998 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 196 0 115 196 0 115 232585468 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 220 104 12 208 116 247133971 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 90 208 76 14 284 0 233265513 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall102 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 2 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 2 0 2 0 2190890 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2190890 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 2 2 0 2 3098386 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 1 1 1 1897366 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 0 2 1 1 2898275 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall103 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 4 c e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 0 8 3 8 0 11593101 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 6 0 15 1 5 13638181 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 15 0 9 10 5 4 17146428 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 13 2 7 6 9 14899664 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 13 0 11 13 0 18525657 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall104 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 0 10 6 10 0 16248076 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 6 13 0 15 4 9 19256167 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 4 0 14 0 4 10733126 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 6 2 6 0 8485281 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 8 15 1 7 16 17492855 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall105 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 7 0 14 7 0 15336231 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 12 0 6 6 6 0 11384199 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 12 0 12 0 12 13145341 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 16 8 8 8 16 23186202 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 10 0 10 0 10 0 10954451 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall106 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 4 0 8 4 0 8763560 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 0 7 3 4 3 9919677 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 5 2 7 0 7 9359487 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 0 9 4 0 9 9295160 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 9 9 0 9 9 13942740 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall107 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 2 1 5 3 0 6480740 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 1 1 3 2 0 4242640 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 3 0 4 0 3 4242640 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 3 2 3 0 5 5019960 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 2 4 0 6 0 6196773 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall108 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20 10 0 20 10 0 21908902 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 18 4 14 12 10 8 28481572 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 18 0 13 18 0 13 23698101 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 6 21 8 0 27 21799082 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 14 21 0 14 21 26563132 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall109 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2449489 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 1 1 1 2898275 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 1 2 0 2 2898275 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 2 0 2 2190890 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 1 0 3 1 2683281 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
