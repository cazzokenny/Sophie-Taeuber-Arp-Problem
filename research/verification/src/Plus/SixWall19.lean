import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall438 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h10 : R 1 a f) (h13 : R 5 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 863 155 151 712 306 0 710883253 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 488 0 532 127 361 171 623627292 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 196 410 0 606 0 410 573428286 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 496 416 86 410 502 700419874 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 118 532 0 650 0 532 639199499 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 502 184 502 0 686 0 660863072 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall439 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h13 : R 3 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 11 5 0 11 5 0 10488088 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 2 9 4 6 5 13416407 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 7 0 12 0 7 10908712 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 10 0 6 10 0 10954451 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 3 6 7 0 9 10816653 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 6 1 12 0 7 6 11489125 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall441 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 201 0 124 77 124 0 185666367 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 156 35 91 65 126 0 176156180 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 109 104 0 156 57 47 173893645 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 69 187 59 10 246 0 174547987 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 183 0 126 57 126 173896520 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 107 108 107 0 215 185905890 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall442 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 4 b e) (h10 : R 5 a f) (h12 : R 5 c f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 235 0 73 176 59 14 175581889 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 167 56 28 139 84 0 165142362 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 167 0 167 0 167 167000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 65 158 65 0 223 0 157368993 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 194 0 96 98 96 167427596 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 110 0 181 0 110 71 166493243 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall443 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h7 : R 5 b e) (h8 : R 2 c e) (h10 : R 5 a f) (h12 : R 4 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 85 0 34 77 8 26 75604232 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 25 60 8 85 0 68 89218832 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 51 0 53 25 26 27 68774995 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 17 43 17 0 60 0 41844951 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 15 3 68 0 18 53 47148700 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 44 26 0 44 26 47833042 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall444 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 3 c e) (h9 : R 5 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 6 4 0 6 4 0 6928203 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 1 5 4 0 6 6855654 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 4 0 8 0 4 6928203 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 8 3 0 10 1 7483314 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 0 7 2 3 4 7810249 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 4 1 4 5 7000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall445 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h10 : R 2 a f) (h11 : R 2 b f) (h13 : R 4 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2042 0 1242 800 1242 0 1878766616 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1207 217 868 1424 0 1085 1744417094 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1050 1224 0 1207 1067 157 1711749689 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 774 1860 629 145 2489 0 1859389953 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1067 1085 473 594 1558 1760977853 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1048 1063 1048 0 2111 1823828939 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall446 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h10 : R 5 a f) (h12 : R 5 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 845 0 274 652 193 81 652541952 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 549 182 105 731 0 287 621667113 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 0 549 0 549 0 549 549000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 236 570 236 0 806 0 569856122 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 484 287 114 370 401 612512857 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 409 75 630 0 484 221 665251080 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall447 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 1 a f) (h11 : R 2 b f) (h13 : R 4 d f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 44 44 0 44 44 0 62225396 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 44 39 44 44 39 44 103614670 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 22 22 0 44 0 22 38105117 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 33 66 0 33 66 0 66000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 33 6 78 0 39 45 70675313 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 44 44 0 44 44 62225396 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall448 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h10 : R 5 a f) (h11 : R 4 b f) (h12 : R 4 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 1254 0 1638 820 434 1204 1979835346 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 1609 0 811 798 811 0 1397167491 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1008 1021 0 1609 420 601 1710080992 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 791 1918 335 456 2253 0 1857961517 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1232 1217 1232 0 2449 2125208695 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1231 1204 0 1231 1204 1721699160 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall449 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h9 : R 4 d e) (h11 : R 5 b f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 182 0 111 71 111 0 167579831 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 168 0 82 168 0 82 165987951 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 28 140 0 168 0 140 165650233 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 73 177 59 14 236 0 175997159 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 96 97 96 0 193 166853228 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 65 0 222 0 65 157 156955407 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall450 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 2 c d) (h9 : R 1 d e) (h10 : R 4 a f) (h11 : R 2 b f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 4 0 4 0 4 0 4000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 4 0 2 4 0 2 4000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 0 2 4 0 2 4000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 1 1 0 2 0 1732050 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 4 0 4 2 2 5291502 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall451 (g : Table s a b c d e f) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 5 d e) (h11 : R 5 b f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 1 0 2 0 1 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 2 0 2 0 2 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall452 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 2 b e) (h12 : R 1 c f) (h13 : R 3 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 3 0 1 2 1 0 2236067 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 3 0 3 0 3 0 3000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1 2 2 3 0 4 4472135 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 4 0 2 3464101 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 1 4 0 5 0 4898979 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall453 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 2 c d) (h6 : R 0 a e) (h9 : R 4 d e) (h10 : R 5 a f) (h11 : R 1 b f) (h12 : R 3 c f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 2 0 1 1 1 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 1 1 0 1 1 1414213 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 1 0 1 0 1 1000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 0 2 0 2 0 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall454 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h6 : R 0 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 4 d e) (h10 : R 1 a f) (h12 : R 1 c f) (h13 : R 5 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 865 157 150 715 307 0 713168984 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 513 0 446 178 335 111 587682737 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 162 516 0 678 0 516 658361602 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 0 523 416 77 446 493 713967086 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 165 446 0 611 0 446 588299243 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 493 180 493 0 673 0 648482073 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall455 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 5 b e) (h8 : R 4 c e) (h9 : R 0 d e) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 0 2 6 2 0 5291502 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 8 0 8 0 8 8000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 4 1 4 0 5 0 4898979 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 12 0 8 4 11313708 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 5 8 8 0 13 13527749 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  simp only [R] at *
  omega
theorem wall456 (g : Table s a b c d e f) (h0 : R 0 a b) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h9 : R 3 d e) (h10 : R 5 a f) (h11 : R 5 b f) (h12 : R 3 c f) (h13 : R 3 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 20 0 6 17 3 3 15198684 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 0 20 0 20 0 20 20000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 10 9 0 10 13416407 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 18 0 18 8 10 23409399 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 9 3 9 0 12 0 11618950 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 18 0 23 0 18 5 22449944 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
