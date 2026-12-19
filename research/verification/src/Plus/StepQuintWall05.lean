import Plus.StepQuintBound
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 8000000
variable {s : Int} {a b c d e p q : Box}

theorem wall60 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 4 b d) (h8 : R 2 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 15 0 28 0 15 14732916 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 21 0 23 0 21 2 13612278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 12 0 22 12 0 22 13651115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 21 0 6 15 6 8731282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 5 0 22 5 0 22 8811756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall61 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 2 0 2 2 0 2 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have x1 := g.second.ok
  have y2 := g.third.inside
  have z2 := tangent g.third 2 2 0 2 2 0 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 2 0 2 0 2 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 2 0 2 0 2 0 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R,Box.ok] at *
  omega

theorem wall62 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h5 : R 0 c d) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 28 10 0 38 0 10 15262410 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 13 0 13 0 13 7723150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 16 12 1 15 13 0 12102503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 25 0 11 15 10 1 12602520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 12 0 23 0 12 11 12000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall63 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h5 : R 2 c d) (h7 : R 0 b e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 19 0 3 19 0 3 6343129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 19 0 20 19 0 20 16377890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 4 0 20 4 0 20 7514691 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 14 6 14 0 20 11334486 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 33 0 14 19 14 0 16029384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall64 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 2 a d) (h5 : R 5 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 82 0 234 82 0 234 116380713 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 82 0 14 82 0 14 28466698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 157 77 157 0 234 131274745 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 145 0 234 145 0 234 154759775 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 302 0 157 145 157 0 157381888 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall65 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 0 a e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 12 0 26 0 12 13015827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 10 0 16 10 0 16 10627378 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 9 0 25 0 9 16 11412067 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 12 7 9 3 16 10341236 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 16 0 21 4 12 9 13651115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall66 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 2 b c) (h4 : R 3 b d) (h5 : R 2 c d) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 9 0 2 9 0 2 3564531 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 24 0 27 24 0 27 21387186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 9 0 27 9 0 27 13096923 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 24 0 27 24 0 27 21387186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall67 (g : Table s a b c d e) (h2 : R 2 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have z1 := tangent g.second 2 0 3 2 0 3 2057983 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 0 3 1 0 3 1455213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 2 1 2 3 0 3 2449489 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 0 1 0 1 0 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall68 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 190 0 84 190 0 84 106140860 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 190 38 190 0 228 133557654 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 121 69 123 0 190 2 106438051 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 118 90 118 0 208 111403875 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 187 0 224 0 187 37 131247857 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall69 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 4 12 18 0 16 14058700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 22 0 7 22 0 7 10426211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 26 0 9 22 4 5 12630495 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 8 9 3 17 0 12 10742986 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 9 0 25 0 9 16 11412067 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall70 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 0 c d) (h8 : R 2 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 21 0 4 21 0 4 7700267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 21 11 21 0 32 17852335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 21 0 21 0 21 0 12475859 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 21 0 11 21 0 11 12769448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 5 0 21 5 0 21 8609160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall71 (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h8 : R 1 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 2 0 2 0 2 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have x1 := g.second.ok
  have y2 := g.third.inside
  have z2 := tangent g.third 2 2 0 2 2 0 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 2 2 0 2 2 0 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 2 0 2 0 2 0 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R,Box.ok] at *
  omega

end Quint05
