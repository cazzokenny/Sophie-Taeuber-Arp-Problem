import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall120 (g : Table s a b c d e) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 4 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 8 10 0 8 13856406 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1 14 0 14 1 13 16358484 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 2 10 0 12 0 12961481 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 13 4 10 3 14 17798876 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14 1 12 2 13 0 16248076 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall121 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 56 25 2 54 27 0 60199667 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 27 77 4 33 71 83985713 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 38 14 38 0 52 0 54859821 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 52 25 52 0 77 79779696 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 52 63 0 52 63 88670175 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall122 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 8 0 16 8 0 17527121 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 4 9 0 4 9 9295160 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 14 7 7 7 14 20287927 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 9 0 9 0 9 9859006 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 14 0 14 0 14 0 15336231 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall123 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h8 : R 4 c e) (h9 : R 3 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 14 0 14 0 15336231 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 9 4 0 9 9295160 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 16 0 8 16 0 17527121 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 9 0 9 0 9 9859006 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 7 7 14 0 14 20287927 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall124 (g : Table s a b c d e) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 52 0 38 14 38 0 54859821 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 22 3 52 18 7 48 56836607 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 38 76 4 34 80 0 85304161 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 77 0 52 25 52 79779696 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 52 63 0 52 63 0 88670175 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall125 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h9 : R 2 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 12 0 7 12 0 14198591 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 5 3 10 8 0 13 15453155 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 12 0 7 12 0 14198591 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 9 10 0 9 10 14696938 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 8 0 13 5 3 10 15453155 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall126 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 12 0 7 12 0 7 14198591 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 10 0 9 10 0 14696938 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 0 7 12 0 7 14198591 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 13 5 3 10 8 15453155 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 10 8 0 13 5 15453155 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall127 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 77 6 20 57 26 0 65763211 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 21 58 13 40 39 32 87175684 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 58 0 29 58 0 29 63535816 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 37 58 0 37 58 0 71766287 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 64 42 0 64 42 80319362 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall128 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 14 0 5 11 3 2 12537942 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 7 0 13 7 0 13 14778362 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 11 3 2 14 0 5 12537942 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 11 8 7 4 15 18363006 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 4 15 0 11 8 18363006 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall129 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h9 : R 4 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 26 0 9 19 7 2 22423202 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 14 0 20 14 0 20 25922962 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 18 6 5 14 10 1 21688706 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 16 13 12 4 25 28057084 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 14 22 0 14 22 27188232 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
end Five
