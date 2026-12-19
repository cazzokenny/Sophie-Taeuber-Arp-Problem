import Plus.StepQuintBound
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 8000000
variable {s : Int} {a b c d e p q : Box}

theorem wall84 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 0 b c) (h4 : R 2 b d) (h6 : R 0 a e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 18 0 32 0 18 17094890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 18 0 22 0 18 4 12852099 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 18 0 3 18 0 3 6173949 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 5 0 22 5 0 22 8811756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 13 0 22 13 0 22 14208530 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall85 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 0 c d) (h7 : R 2 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 13 0 20 13 0 20 13547302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 33 0 20 13 20 0 18019597 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 20 0 3 20 0 3 6507913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 20 0 20 0 20 11881770 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 4 0 20 4 0 20 7514691 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall86 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 2 0 1 2 0 1 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 0 1 2 0 1 1188177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 1 0 2 0 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 1 0 1 0 1 594088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 2 0 3 0 2 1 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall87 (g : Table s a b c d e) (h1 : R 1 a c) (h4 : R 2 b d) (h5 : R 0 c d) (h6 : R 0 a e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 15 16 0 31 0 16 16117217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 2 0 11 2 0 11 3940737 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 17 0 16 1 16 0 10082016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 17 0 11 17 0 11 11489125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 15 0 27 15 0 27 16908055 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall88 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h4 : R 2 b d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 21 11 0 32 0 11 14344500 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 21 0 9 21 0 9 11550401 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 17 15 0 21 11 4 14720933 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 7 0 9 7 0 9 6668627 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 22 0 15 7 15 0 12390698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall89 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 3 c d) (h7 : R 2 b e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 10 0 21 10 0 21 12175191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 40 0 16 24 16 0 19010832 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 14 0 5 14 0 5 7029350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 14 16 0 30 0 16 15762949 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 3 0 16 3 0 16 5820855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall90 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 200 0 35 200 0 35 70293502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 200 108 200 0 308 171361331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 30 220 0 50 200 20 87312825 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 136 0 244 0 136 108 129984614 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 84 0 328 0 84 244 130223337 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall91 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 3 1 0 4 0 1 1571810 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 1 2 0 3 0 2 1680336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 1 1 1 0 2 0 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 1 0 2 0 1 1 1028991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 3 0 1 2 1 0 1328422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall92 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 2 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 23 10 0 33 0 10 14058700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 0 13 0 13 0 13 7723150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 4 24 1 5 23 2 10203805 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 24 0 24 0 24 0 14258124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 10 0 24 10 0 24 13015827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall93 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 26 0 4 26 0 4 8568066 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 26 0 4 26 0 4 8568066 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 26 0 15 26 0 15 16591989 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 0 12 3 12 0 15 8731282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 38 0 12 26 12 0 16463864 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall94 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h4 : R 2 b d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 19 10 0 29 0 10 13015827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 19 0 10 19 0 10 11580917 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 29 0 14 19 10 4 15852259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 11 0 10 11 0 10 8811756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 11 0 14 11 0 14 10426211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

theorem wall95 (g : Table s a b c d e) (h1 : R 2 a c) (h4 : R 3 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h9 : R 1 d e) : False := by
  have gp := g.pos
  have y0 := g.first.inside
  have z0 := tangent g.first 14 0 23 14 0 23 15076276 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y1 := g.second.inside
  have z1 := tangent g.second 9 0 2 9 0 2 3564531 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y2 := g.third.inside
  have z2 := tangent g.third 0 23 0 23 0 23 13664036 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y3 := g.fourth.inside
  have z3 := tangent g.fourth 9 16 7 2 23 0 11350045 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y4 := g.fifth.inside
  have z4 := tangent g.fifth 30 0 16 14 16 0 15762949 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [R] at *
  omega

end Quint05
