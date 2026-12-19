import Plus.FiveBound
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem wall130 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 0 b d) (h6 : R 2 a e) (h9 : R 5 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1 0 1 0 1 0 1095445 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have w1 := g.second.ok
  have u1 := g.second.inside
  have t3 := tangent g.fourth 0 1 0 1 0 1 1095445 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have w4 := g.fifth.ok
  have u4 := g.fifth.inside
  simp only [R,Box.ok] at *
  omega
end Five
