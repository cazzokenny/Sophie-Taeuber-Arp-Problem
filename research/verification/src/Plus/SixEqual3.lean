import Plus.SixRigid
import Plus.SixSym
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
namespace Case066
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 2 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 4 c f) : False := by
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm ((((((Cong.refl b).trans (Cong.mirror b)).trans (Cong.turn (mirror b))).trans (Cong.turn (turn (mirror b)))).trans (Cong.turn (turn (turn (mirror b))))).trans (Cong.turn (turn (turn (turn (mirror b)))))))
  apply rigidity g.first g.f0.second 2 0 1 2 0 1 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,turn,mirror] at *;omega
end Case066
namespace Case111
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h7 : R 0 b e) (h8 : R 2 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 3 e f) : False := by
  have t0 := tangent g.first 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2 1 0 2 1 0 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 2 1 0 2 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1 2 0 1 2 0 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm (Cong.refl b))
  apply rigidity g.first g.r0.second 2 1 0 2 1 0 2 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R] at *;omega
end Case111
namespace Case199
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 4 c f) : False := by
  have t0 := tangent g.first 24 0 12 24 0 12 24000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 25 0 18 7 18 0 24000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 18 0 20 6 12 24000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 16 18 0 16 18 0 24000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 11 6 12 17 0 18 24000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 24 12 0 24 12 24000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pafbcde.distinct
  apply Cong.trans _ (Cong.symm (((((((Cong.refl f).trans (Cong.mirror f)).trans (Cong.turn (mirror f))).trans (Cong.turn (turn (mirror f)))).trans (Cong.turn (turn (turn (mirror f))))).trans (Cong.turn (turn (turn (turn (mirror f)))))).trans (Cong.turn (turn (turn (turn (turn (mirror f))))))))
  apply rigidity g.first g.f1.sixth 24 0 12 24 0 12 24 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,turn,mirror] at *;omega
end Case199
namespace Case396
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 1 b c) (h5 : R 2 c d) (h9 : R 3 d e) (h10 : R 2 a f) (h14 : R 4 e f) : False := by
  have t0 := tangent g.first 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 0 1 0 1 0 1000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  apply g.pabcdef.distinct
  apply Cong.trans _ (Cong.symm ((((((Cong.refl b).trans (Cong.turn b)).trans (Cong.turn (turn b))).trans (Cong.turn (turn (turn b)))).trans (Cong.turn (turn (turn (turn b))))).trans (Cong.turn (turn (turn (turn (turn b)))))))
  apply rigidity g.first g.r1.second 1 0 1 0 1 0 1 (by decide) (by decide) (by decide)
  all_goals simp only [charge,R,turn] at *;omega
end Case396
end SixTiles
