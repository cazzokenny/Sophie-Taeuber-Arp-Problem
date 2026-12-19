import Plus.StepPanBound
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 12000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

theorem wall24 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h4 : R 1 b d) (h5 : R 3 c d) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 3 0 1 3 0 1 1897366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 3 3 3 0 6 4024922 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 3 1 3 0 4 3000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 3 0 3 0 3 0 2323790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall25 (g : Table s a b c d e) (h2 : R 3 b c) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have z1 := tangent g.second 0 24 34 24 0 58 36397802 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 24 0 7 24 0 7 14198591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 24 0 33 24 0 33 30828558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 5 58 5 0 63 19052558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall26 (g : Table s a b c d e) (h2 : R 2 b c) (h4 : R 5 b d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have z1 := tangent g.second 0 6 41 6 0 47 17798876 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 17 0 41 17 0 41 28920580 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 5 48 5 0 53 17406895 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 17 53 17 0 70 35420333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall27 (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 5 c d) (h7 : R 5 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 0 17 37 17 0 54 30466374 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 25 0 16 9 16 18066543 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 16 1 43 0 17 27 26899814 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 9 28 9 0 37 18734993 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 1 16 1 0 17 4449719 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall28 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 5 b c) (h5 : R 0 c d) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 24 0 39 0 24 27885480 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 15 18 15 0 33 21424285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 24 0 33 0 24 9 24592681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 24 0 24 0 24 18590320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 2 24 2 0 26 7745966 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall29 (g : Table s a b c d e) (h2 : R 2 b c) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h9 : R 5 d e) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have z1 := tangent g.second 0 25 12 25 0 37 27110883 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 6 6 6 0 12 8049844 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 31 0 33 31 0 33 35037123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 25 33 0 25 33 31464265 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall30 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 29 8 4 37 0 12 22235107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 15 0 15 0 15 11618950 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 14 0 22 14 0 22 19224983 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 23 22 0 23 22 24641428 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 37 0 14 23 14 22449944 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall31 (g : Table s a b c d e) (h2 : R 1 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y1 := g.second.inside
  have z1 := tangent g.second 0 26 0 26 0 26 20139513 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 26 38 0 26 38 34432542 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 26 0 38 26 0 38 34432542 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 3 38 3 0 41 11924764 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall32 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 32 2 9 34 0 11 21128180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 20 0 17 20 0 17 20199009 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 20 7 20 0 27 20199009 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 12 17 12 0 29 18198901 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 14 27 0 14 27 21297887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall33 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 17 0 26 17 0 26 23030414 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 31 4 14 17 18 0 23494680 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 31 0 31 0 31 24012496 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 18 8 18 0 26 19162463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 3 31 3 0 34 10816653 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall34 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h3 : R 2 a d) (h5 : R 0 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 14 27 27 0 41 34796551 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 13 0 13 0 13 10069756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 18 0 28 4 14 14 22072607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 18 8 18 0 26 19162463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 0 13 13 0 13 13 14240786 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall35 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 11 16 0 27 0 16 19099738 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 11 0 15 11 0 15 14071247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 12 7 12 0 19 13682105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 12 14 18 10 16 16 26966646 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 1 24 19 11 14 29 28754130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Pan04
