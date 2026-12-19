import Plus.SixRigid
import Plus.SixSym
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
namespace Case065
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h14 : R 4 e f) : False := by
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl b))
  apply rigidity g.first g.r0.second 2 1 0 2 1 0 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case065
namespace Case103
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h14 : R 3 e f) : False := by
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl b))
  apply rigidity g.first g.r0.second 2 1 0 2 1 0 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case103
namespace Case168
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 3 d e) (h10 : R 1 a f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have t0 := tangent g.first 24 12 0 24 12 0 24000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 18 0 17 12 6 24000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 18 0 25 0 18 24000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 17 12 6 11 18 0 24000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 25 0 18 7 18 0 24000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 12 24 0 12 24 24000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pbdacef.distinct
  apply Cong.trans _ (Cong.symm ((((Cong.refl d).trans (Cong.turn d)).trans (Cong.turn (turn d))).trans (Cong.turn (turn (turn d)))))
  apply rigidity g.second g.r3.fourth 11 18 0 17 12 6 24 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,turn] at *;omega
end Case168
namespace Case395
theorem exclude (g : Table s a b c d e f) (h2 : R 1 b c) (h5 : R 2 c d) (h6 : R 0 a e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 5 a f) (h11 : R 3 b f) (h14 : R 5 e f) : False := by
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pbcadef.distinct
  apply Cong.trans _ (Cong.symm ((((((Cong.refl c).trans (Cong.turn c)).trans (Cong.turn (turn c))).trans (Cong.turn (turn (turn c)))).trans (Cong.turn (turn (turn (turn c))))).trans (Cong.turn (turn (turn (turn (turn c)))))))
  apply rigidity g.second g.r1.third 0 2 0 2 0 2 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,turn] at *;omega
end Case395
end SixTiles
