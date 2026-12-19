import Plus.SixBound
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 4000000
variable {s : Int} {a b c d e f : Box}
theorem wall0 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h14 : R 0 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 8 0 16 8 0 16000000 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 19 0 3 16 3 0 10246950 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 21 0 2 19 2 0 8944271 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 19 2 0 21 0 2 8944271 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 16 3 0 19 0 3 10246950 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 16 8 0 16 8 0 16000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall1 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h13 : R 0 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 185 15 44 141 59 0 141046091 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 226 0 41 185 41 0 129811401 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 258 1 33 226 33 1 128537932 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 226 32 0 258 0 32 124450793 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 39 90 0 129 0 90 122963409 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 97 105 0 97 105 0 142723508 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall2 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h13 : R 0 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 2 1 6 3 0 6403124 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 9 0 2 7 2 0 5656854 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 10 0 1 9 1 0 4358898 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 9 1 0 10 0 1 4358898 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 3 0 3 3 0 3 4242640 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 5 0 6 2 3 7141428 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall3 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h10 : R 1 a f) (h13 : R 0 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 12 0 16 12 0 19595917 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 19 0 3 16 3 0 10246950 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 20 0 1 19 1 0 6244997 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 17 3 0 20 0 3 10535653 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 5 12 5 0 17 0 12041594 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 12 17 0 17 12 5 23515952 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall4 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h14 : R 5 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 16 12 0 16 12 0 19595917 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 18 0 2 16 2 0 8246211 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 19 0 1 18 1 0 6082762 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 19 1 1 19 1 1 8831760 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 15 0 19 0 15 18574175 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 12 0 16 0 12 4 15491933 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall5 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h12 : R 0 c f) (h13 : R 1 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 200 6 54 146 60 0 145203305 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 245 0 45 200 45 0 141509716 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 282 0 37 245 37 0 139638819 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 124 65 0 189 0 65 142635900 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 124 0 77 124 0 77 138188277 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 16 148 0 93 71 77 146965982 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall6 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h12 : R 0 c f) (h13 : R 1 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 86 0 23 63 23 0 58540584 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 98 0 12 86 12 0 46989360 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 60 56 0 83 33 23 93632259 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 60 60 0 60 60 0 84852813 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 11 60 0 15 56 4 42237424 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall7 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h13 : R 2 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 10 0 3 7 3 0 7141428 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 11 0 1 10 1 0 4582575 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 12 0 1 11 1 0 4795831 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 14 0 5 12 2 3 11661903 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 7 0 14 0 7 12124355 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 7 5 0 7 5 8366600 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall8 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h12 : R 0 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 70 13 11 59 24 0 56912213 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 84 0 14 70 14 0 46432747 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 95 0 10 85 10 0 42426406 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 50 0 25 49 1 24 49989998 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 49 0 25 49 0 25 49497474 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 59 4 46 13 50 61514225 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall9 (g : Table s a b c d e f) (h2 : R 0 b c) (h9 : R 0 d e) (h12 : R 0 c f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 1 8 1 0 4123105 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 7 0 9 0 7 2 8774964 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 7 9 0 7 9 0 11224972 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 9 0 9 0 9 9000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall10 (g : Table s a b c d e f) (h9 : R 0 d e) (h12 : R 0 c f) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t2 := tangent g.third 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 3 0 3 0 3 0 3000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 3 0 3 0 3 3000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 2 3 0 2 3 0 3464101 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall11 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h12 : R 0 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 66 47 0 66 47 0 78765474 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 73 0 7 66 7 0 31192947 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 74 0 1 73 1 0 12124355 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 45 4 1 48 1 4 21748563 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 45 55 0 45 55 0 70356236 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 18 55 1 26 47 9 54240206 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall12 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h13 : R 5 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 4 0 1 3 1 0 2645751 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 5 0 1 4 1 0 3000000 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 2 5 0 3 5385164 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1 3 0 4 0 3 3872983 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 3 0 3 0 3 0 3000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall13 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h11 : R 0 b f) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 2118 115 538 1580 653 0 1573742037 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 2593 0 475 2118 475 0 1495902737 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 1727 651 0 1952 426 225 1578251881 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 1727 0 601 1727 0 601 1440782426 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 1520 207 470 1727 0 677 1515093726 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 1406 431 640 766 1071 1613087722 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall14 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h12 : R 2 c f) (h13 : R 1 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 63 0 17 46 17 0 43046486 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 71 0 9 62 9 0 34597687 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 99 0 28 71 28 0 68992753 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 50 50 0 100 0 50 86602540 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 37 13 0 50 0 13 33630343 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 50 28 0 50 28 52915026 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall15 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h11 : R 0 b f) (h12 : R 2 c f) (h13 : R 2 d f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 8 1 2 6 3 0 6633249 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 2 8 2 0 6000000 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 8 0 3 6 2 1 6633249 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 8 0 3 8 0 3 6928203 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 2 0 8 0 2 5291502 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 5 2 4 1 6 6633249 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall16 (g : Table s a b c d e f) (h0 : R 0 a b) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h11 : R 0 b f) (h12 : R 4 c f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 49 64 0 49 64 0 79195959 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 50 0 1 49 1 0 9949874 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 51 12 51 0 63 0 61846584 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 48 3 0 51 0 3 17233687 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 48 36 0 48 36 0 58787753 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 15 99 0 50 64 35 93139680 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall17 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 1 a f) (h12 : R 5 c f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 9 4 0 9 4 0 8485281 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 10 0 1 9 1 0 4358898 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 7 3 2 10 0 5 9539392 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 1 0 7 0 1 3605551 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 4 2 0 6 0 2 4472135 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 4 0 5 0 4 1 4898979 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall18 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h13 : R 1 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t0 := tangent g.first 7 0 2 5 2 0 4898979 (by decide) (by decide) (by decide)
  have u0 := g.first.inside
  have t1 := tangent g.second 8 0 1 7 1 0 3872983 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 9 0 1 8 1 0 4123105 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 6 5 0 9 2 3 9000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 6 5 0 6 5 0 7745966 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have w5 := g.sixth.ok
  have u5 := g.sixth.inside
  simp only [R,Box.ok] at *
  omega
theorem wall19 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 4 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall20 (g : Table s a b c d e f) (h5 : R 0 c d) (h9 : R 0 d e) (h13 : R 4 d f) (h14 : R 1 e f) : False := by
  have pos := g.pos
  have t2 := tangent g.third 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 4 1 2 2 3 0 4472135 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 0 4 0 4 0 4 4000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 1 3 1 0 4 0 2645751 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
theorem wall21 (g : Table s a b c d e f) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h12 : R 1 c f) (h13 : R 4 d f) (h14 : R 2 e f) : False := by
  have pos := g.pos
  have t1 := tangent g.second 2 0 1 1 1 0 1732050 (by decide) (by decide) (by decide)
  have u1 := g.second.inside
  have t2 := tangent g.third 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u2 := g.third.inside
  have t3 := tangent g.fourth 2 2 0 2 2 0 2828427 (by decide) (by decide) (by decide)
  have u3 := g.fourth.inside
  have t4 := tangent g.fifth 2 0 1 2 0 1 2000000 (by decide) (by decide) (by decide)
  have u4 := g.fifth.inside
  have t5 := tangent g.sixth 0 2 1 0 2 1 2000000 (by decide) (by decide) (by decide)
  have u5 := g.sixth.inside
  simp only [R] at *
  omega
end SixTiles
