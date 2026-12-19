import Plus.SixRigid
import Plus.SixSym
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
namespace Case049
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl b))
  apply rigidity g.first g.r0.second 2 0 1 2 0 1 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case049
namespace Case098
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 0 b d) (h5 : R 1 c d) (h7 : R 0 b e) (h9 : R 1 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) : False := by
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl b))
  apply rigidity g.first g.r0.second 2 0 1 2 0 1 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case098
namespace Case138
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h14 : R 2 e f) : False := by
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 2 0 1 2 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl b))
  apply rigidity g.first g.r0.second 2 1 0 2 1 0 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case138
namespace Case385
theorem exclude (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h10 : R 5 a f) (h11 : R 4 b f) : False := by
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pacbdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl c))
  apply rigidity g.first g.r0.third 2 0 1 2 0 1 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case385
end SixTiles
