import Plus.FiveTree08
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch360 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch353 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch358 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch359 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch361 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch349 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch360 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5)
  · exact branch256 g.pacbed.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=c) (b:=d) h5)
  · exact branch256 g.pbcaed.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=c) (b:=d) h5)
theorem branch362 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch334 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch361 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch294 g.pbdaec.r3 (passr3_0 (a:=b) (b:=d) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch301 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch363 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall43 g.pdecba.f0 (passf0_0 (a:=d) (b:=e) h9) (passf0_1 (a:=e) (b:=c) h8) (passf0_2 (a:=c) (b:=b) h2) (passf0_2 (a:=d) (b:=a) h3) (passf0_1 (a:=e) (b:=a) h6) (passf0_3 (a:=b) (b:=a) h0))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r4 (passr4_5 (a:=b) (b:=d) h4) (passr4_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall43 g.pcbaed.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_1 (a:=b) (b:=a) h0) (passf4_2 (a:=a) (b:=e) h6) (passf4_2 (a:=c) (b:=d) h5) (passf4_1 (a:=b) (b:=d) h4) (passf4_3 (a:=e) (b:=d) h9))
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch364 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch363 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch361 g.pcaedb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_2 (a:=a) (b:=d) h3)
  · exact branch256 g.pbcade.r2 (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch365 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall7 g.pcbdae.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=e) h8) (passr3_3 (a:=d) (b:=e) h9) (passr3_5 (a:=a) (b:=e) h6))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r4 (passr4_5 (a:=b) (b:=d) h4) (passr4_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall43 g.pcbaed.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_1 (a:=b) (b:=a) h0) (passf4_2 (a:=a) (b:=e) h6) (passf4_2 (a:=c) (b:=d) h5) (passf4_1 (a:=b) (b:=d) h4) (passf4_3 (a:=e) (b:=d) h9))
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch366 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch363 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch361 g.pcaedb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_2 (a:=a) (b:=d) h3)
  · exact branch365 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch367 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall7 g.pdaecb.r5 (passr5_0 (a:=d) (b:=c) h5) (passr5_1 (a:=e) (b:=c) h8) (passr5_1 (a:=d) (b:=b) h4) (passr5_3 (a:=e) (b:=b) h7) (passr5_5 (a:=c) (b:=b) h2))
  · exact False.elim (wall11 g.pdaecb.r5 (passr5_0 (a:=d) (b:=c) h5) (passr5_2 (a:=e) (b:=c) h8) (passr5_1 (a:=d) (b:=b) h4) (passr5_3 (a:=e) (b:=b) h7) (passr5_5 (a:=c) (b:=b) h2))
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch368 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact False.elim (wall1 g.pcadeb.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_2 (a:=a) (b:=e) h6) (passf1_1 (a:=d) (b:=b) h4) (passf1_3 (a:=e) (b:=b) h7))
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch294 g.pbdaec.r3 (passr3_0 (a:=b) (b:=d) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch367 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch369 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch362 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch366 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch368 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch370 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch334 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch361 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch294 g.pbdaec.r3 (passr3_0 (a:=b) (b:=d) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch318 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch371 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch321 g.pcbade.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_1 (a:=b) (b:=a) h0) (passf4_1 (a:=c) (b:=d) h5) (passf4_1 (a:=b) (b:=d) h4) (passf4_3 (a:=a) (b:=d) h3) (passf4_2 (a:=c) (b:=e) h8) (passf4_3 (a:=b) (b:=e) h7)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch370 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_3 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch372 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch294 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=e) (b:=c) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch370 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_3 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch373 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch371 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch372 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch294 g.pbdaec.r3 (passr3_0 (a:=b) (b:=d) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=b) (b:=e) h7)
theorem branch374 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch370 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_3 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch373 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_3 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
theorem branch375 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch370 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch373 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch374 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch376 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch369 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch375 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5)
  · exact branch256 g.pacbed.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall11 g.pceabd.r4 (passr4_0 (a:=c) (b:=b) h2) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=c) (b:=d) h5) (passr4_3 (a:=a) (b:=d) h3) (passr4_5 (a:=b) (b:=d) h4))
theorem branch377 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 5 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbcaed.r0 (passr0_5 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall8 g.pabecd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_5 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5))
  · exact branch256 g.pacbed.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall11 g.paecdb.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_2 (a:=c) (b:=d) h5) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=c) (b:=b) h2) (passf1_5 (a:=d) (b:=b) h4))
theorem branch378 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch256 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=d) (b:=b) h4)
  · exact branch334 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch361 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch376 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4)
  · exact branch256 g.pcdaeb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=d) (b:=b) h4)
  · exact branch377 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_5 (a:=b) (b:=d) h4)
theorem branch379 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch378 g.peacbd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=e) (b:=b) h7)
  · exact branch378 g.pcaedb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5)
  · exact branch378 g.pcbead.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_1 (a:=c) (b:=a) h1)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch380 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch378 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_1 (a:=b) (b:=e) h7)
  · exact branch379 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=b) (b:=e) h7)
theorem branch381 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch378 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_1 (a:=b) (b:=e) h7)
  · exact False.elim (wall11 g.pdceba.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=e) (b:=b) h7) (passr4_1 (a:=d) (b:=a) h3) (passr4_3 (a:=e) (b:=a) h6) (passr4_5 (a:=b) (b:=a) h0))
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact False.elim (wall11 g.pedcab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=c) (b:=a) h1) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=c) (b:=b) h2) (passr1_5 (a:=a) (b:=b) h0))
theorem branch382 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch378 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch380 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch381 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch256 g.pdebca.r0 (passr0_5 (a:=d) (b:=a) h3) (passr0_2 (a:=e) (b:=a) h6)
theorem branch383 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch378 g.pcadeb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=d) h5) (passf3_1 (a:=a) (b:=d) h3) (passf3_1 (a:=c) (b:=e) h8)
  · exact branch294 g.pcadeb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=d) h5) (passf3_1 (a:=a) (b:=d) h3) (passf3_0 (a:=c) (b:=e) h8)
  · exact branch382 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_2 (a:=b) (b:=c) h2)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch384 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch378 g.pcadeb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=d) h5) (passf3_1 (a:=a) (b:=d) h3) (passf3_1 (a:=c) (b:=e) h8)
  · exact branch294 g.pcadeb.f3 (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=c) (b:=d) h5) (passf3_1 (a:=a) (b:=d) h3) (passf3_0 (a:=c) (b:=e) h8)
  · exact branch378 g.pcbead.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_1 (a:=c) (b:=a) h1)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch385 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbdcea.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_0 (a:=b) (b:=c) h2) (passf1_1 (a:=d) (b:=c) h5) (passf1_0 (a:=b) (b:=e) h7)
  · exact branch383 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch384 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=b) (b:=e) h7)
theorem branch386 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbdcea.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_0 (a:=b) (b:=c) h2) (passf1_1 (a:=d) (b:=c) h5) (passf1_0 (a:=b) (b:=e) h7)
  · exact False.elim (wall7 g.pdceba.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_1 (a:=e) (b:=b) h7) (passr4_1 (a:=d) (b:=a) h3) (passr4_3 (a:=e) (b:=a) h6) (passr4_5 (a:=b) (b:=a) h0))
  · exact False.elim (wall11 g.pdceba.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=e) (b:=b) h7) (passr4_1 (a:=d) (b:=a) h3) (passr4_3 (a:=e) (b:=a) h6) (passr4_5 (a:=b) (b:=a) h0))
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact False.elim (wall11 g.pedcab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=c) (b:=a) h1) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=c) (b:=b) h2) (passr1_5 (a:=a) (b:=b) h0))
theorem branch387 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) (h5 : R 3 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch378 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch385 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch386 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch256 g.pdebca.r0 (passr0_5 (a:=d) (b:=a) h3) (passr0_2 (a:=e) (b:=a) h6)
theorem branch388 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch382 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch387 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5)
  · exact branch256 g.pbcaed.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=c) (b:=d) h5)
  · exact branch256 g.pacbed.r3 (passr3_5 (a:=a) (b:=d) h3) (passr3_2 (a:=c) (b:=d) h5)
theorem branch389 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch294 g.pdabce.r5 (passr5_0 (a:=d) (b:=a) h3) (passr5_0 (a:=d) (b:=b) h4) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=d) (b:=c) h5)
  · exact branch378 g.pdabce.r5 (passr5_0 (a:=d) (b:=a) h3) (passr5_0 (a:=d) (b:=b) h4) (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=d) (b:=c) h5)
  · exact branch388 g.pdabce.r5 (passr5_0 (a:=d) (b:=a) h3) (passr5_0 (a:=d) (b:=b) h4) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=d) (b:=c) h5) (passr5_1 (a:=a) (b:=c) h1)
  · exact branch256 g.pacbed.r3 (passr3_5 (a:=a) (b:=d) h3) (passr3_2 (a:=c) (b:=d) h5)
theorem branch390 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch388 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch378 g.pbadec.f3 (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=b) (b:=d) h4) (passf3_1 (a:=a) (b:=d) h3) (passf3_1 (a:=b) (b:=e) h7)
  · exact branch294 g.pbadec.f3 (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=b) (b:=d) h4) (passf3_1 (a:=a) (b:=d) h3) (passf3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=b) (b:=e) h7)
theorem branch391 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch390 g.pbadce.f3 (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=b) (b:=d) h4) (passf3_1 (a:=a) (b:=d) h3) (passf3_2 (a:=b) (b:=c) h2) (passf3_3 (a:=a) (b:=c) h1) (passf3_2 (a:=b) (b:=e) h7)
  · exact branch378 g.pbadec.f3 (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=b) (b:=d) h4) (passf3_1 (a:=a) (b:=d) h3) (passf3_1 (a:=b) (b:=e) h7)
  · exact branch294 g.pbadec.f3 (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=b) (b:=d) h4) (passf3_1 (a:=a) (b:=d) h3) (passf3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact False.elim (wall11 g.pedcab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=c) (b:=a) h1) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=c) (b:=b) h2) (passr1_5 (a:=a) (b:=b) h0))
theorem branch392 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch378 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch390 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch391 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch256 g.pdebca.r0 (passr0_5 (a:=d) (b:=a) h3) (passr0_2 (a:=e) (b:=a) h6)
theorem branch393 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch256 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=d) (b:=b) h4)
  · exact branch388 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch389 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch392 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4)
  · exact branch256 g.pcdaeb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=d) (b:=b) h4)
  · exact branch256 g.pabced.r3 (passr3_5 (a:=a) (b:=d) h3) (passr3_2 (a:=b) (b:=d) h4)
theorem branch394 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 4 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact False.elim (wall1 g.peadbc.r4 (passr4_0 (a:=a) (b:=d) h3) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=d) (b:=c) h5) (passr4_3 (a:=b) (b:=c) h2))
  · exact branch378 g.pcadbe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=d) h5) (passr3_1 (a:=a) (b:=d) h3) (passr3_1 (a:=c) (b:=b) h2)
  · exact branch393 g.pdacbe.f1 (passf1_0 (a:=d) (b:=a) h3) (passf1_0 (a:=d) (b:=c) h5) (passf1_1 (a:=a) (b:=c) h1) (passf1_2 (a:=d) (b:=b) h4)
  · exact branch256 g.pbcaed.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=c) (b:=d) h5)
theorem branch395 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 4 a d) (h4 : R 3 b d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r5 (passr5_5 (a:=a) (b:=e) h6) (passr5_2 (a:=b) (b:=e) h7)
  · exact branch394 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch294 g.pbadec.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=b) (b:=d) h4) (passr3_1 (a:=a) (b:=d) h3) (passr3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch393 g.pbadec.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=b) (b:=d) h4) (passr3_1 (a:=a) (b:=d) h3) (passr3_2 (a:=b) (b:=e) h7)
theorem branch396 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 4 a d) (h4 : R 3 b d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch395 g.pbadce.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=b) (b:=d) h4) (passr3_1 (a:=a) (b:=d) h3) (passr3_4 (a:=b) (b:=c) h2) (passr3_3 (a:=a) (b:=c) h1) (passr3_4 (a:=b) (b:=e) h7)
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch294 g.pbadec.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=b) (b:=d) h4) (passr3_1 (a:=a) (b:=d) h3) (passr3_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch393 g.pbadec.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=b) (b:=d) h4) (passr3_1 (a:=a) (b:=d) h3) (passr3_2 (a:=b) (b:=e) h7)
theorem branch397 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 4 a d) (h4 : R 3 b d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch378 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch393 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch395 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch396 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4) (passr0_5 (a:=a) (b:=e) h6)
theorem branch398 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 4 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch256 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=d) (b:=b) h4)
  · exact branch256 g.pabced.r5 (passr5_5 (a:=a) (b:=d) h3) (passr5_2 (a:=b) (b:=d) h4)
  · exact branch394 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch397 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=d) h3) (passr0_3 (a:=b) (b:=d) h4)
  · exact branch256 g.pcdaeb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=d) (b:=b) h4)
  · exact False.elim (wall11 g.pdecab.r1 (passr1_0 (a:=d) (b:=a) h3) (passr1_2 (a:=c) (b:=a) h1) (passr1_1 (a:=d) (b:=b) h4) (passr1_3 (a:=c) (b:=b) h2) (passr1_5 (a:=a) (b:=b) h0))
theorem branch399 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 5 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pacbed.r0 (passr0_5 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch398 g.pbdcae.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_0 (a:=b) (b:=c) h2) (passf1_1 (a:=d) (b:=c) h5) (passf1_4 (a:=b) (b:=a) h0)
  · exact branch256 g.pbcaed.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=c) (b:=d) h5)
  · exact branch393 g.pbdcae.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=b) (b:=c) h2) (passr1_1 (a:=d) (b:=c) h5) (passr1_2 (a:=b) (b:=a) h0)
end Five
