import Plus.FiveTree07
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch320 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch294 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=e) (b:=c) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch319 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch321 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peacbd.f0 (passf0_0 (a:=e) (b:=b) h7) (passf0_2 (a:=c) (b:=b) h2) (passf0_1 (a:=e) (b:=d) h9) (passf0_3 (a:=c) (b:=d) h5) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch256 g.pceabd.r4 (passr4_5 (a:=c) (b:=d) h5) (passr4_2 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch322 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbdcea.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_0 (a:=b) (b:=c) h2) (passf1_1 (a:=d) (b:=c) h5) (passf1_0 (a:=b) (b:=e) h7)
  · exact branch320 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch321 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=b) (b:=e) h7)
theorem branch323 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch319 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch322 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
theorem branch324 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch319 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch322 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch323 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch325 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall44 g.paecdb.r1 (passr1_0 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9) (passr1_4 (a:=c) (b:=d) h5) (passr1_5 (a:=a) (b:=b) h0) (passr1_4 (a:=e) (b:=b) h7) (passr1_3 (a:=c) (b:=b) h2))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch314 g.pedbac.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=b) h4) (passf5_1 (a:=e) (b:=a) h6) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=b) (b:=a) h0)
  · exact Residue.end74 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.pceabd.r0 (passr0_5 (a:=c) (b:=d) h5) (passr0_2 (a:=e) (b:=d) h9)
theorem branch326 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pdeabc.r3 (passr3_5 (a:=d) (b:=c) h5) (passr3_2 (a:=e) (b:=c) h8)
  · exact branch325 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pbcade.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=c) (b:=e) h8)
theorem branch327 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch238 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=d) h4) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=d) (b:=c) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=d) (b:=e) h9)
  · exact branch324 g.paedbc.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_0 (a:=a) (b:=d) h3) (passf1_1 (a:=e) (b:=d) h9) (passf1_1 (a:=a) (b:=b) h0) (passf1_1 (a:=e) (b:=b) h7) (passf1_3 (a:=d) (b:=b) h4)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.pceabd.r0 (passr0_5 (a:=c) (b:=d) h5) (passr0_2 (a:=e) (b:=d) h9)
theorem branch328 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pdeabc.r3 (passr3_5 (a:=d) (b:=c) h5) (passr3_2 (a:=e) (b:=c) h8)
  · exact False.elim (wall1 g.pabedc.r5 (passr5_0 (a:=b) (b:=e) h7) (passr5_2 (a:=b) (b:=d) h4) (passr5_1 (a:=e) (b:=c) h8) (passr5_3 (a:=d) (b:=c) h5))
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.padceb.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_2 (a:=c) (b:=e) h8) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=c) (b:=b) h2) (passf1_5 (a:=e) (b:=b) h7))
theorem branch329 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=b) (b:=c) h2) (passr1_1 (a:=d) (b:=c) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch326 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch327 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch328 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch330 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pdeabc.r3 (passr3_5 (a:=d) (b:=c) h5) (passr3_2 (a:=e) (b:=c) h8)
  · exact False.elim (wall120 g.pedbac.f5 (passf5_1 (a:=d) (b:=b) h4) (passf5_0 (a:=e) (b:=a) h6) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=b) (b:=a) h0) (passf5_5 (a:=e) (b:=c) h8) (passf5_3 (a:=d) (b:=c) h5) (passf5_4 (a:=b) (b:=c) h2) (passf5_5 (a:=a) (b:=c) h1))
  · exact False.elim (wall43 g.peabdc.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=b) (b:=d) h4) (passr5_2 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_3 (a:=d) (b:=c) h5))
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch331 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pdeabc.r3 (passr3_5 (a:=d) (b:=c) h5) (passr3_2 (a:=e) (b:=c) h8)
  · exact False.elim (wall1 g.pbaedc.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_2 (a:=a) (b:=d) h3) (passr5_1 (a:=e) (b:=c) h8) (passr5_3 (a:=d) (b:=c) h5))
  · exact False.elim (wall122 g.paecbd.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=e) (b:=b) h7) (passr0_4 (a:=c) (b:=b) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=b) (b:=d) h4))
  · exact branch294 g.pebacd.r2 (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=e) (b:=a) h6) (passr2_1 (a:=b) (b:=a) h0) (passr2_0 (a:=e) (b:=c) h8)
theorem branch332 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=b) (b:=c) h2) (passr1_1 (a:=d) (b:=c) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact False.elim (wall43 g.pcdbea.f5 (passf5_0 (a:=c) (b:=d) h5) (passf5_1 (a:=d) (b:=b) h4) (passf5_2 (a:=b) (b:=e) h7) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=d) (b:=a) h3) (passf5_3 (a:=e) (b:=a) h6))
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch331 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch333 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 5 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch329 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch330 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch332 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch334 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch314 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch324 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5)
  · exact branch256 g.pacbed.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=c) (b:=d) h5)
  · exact branch333 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5)
theorem branch335 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pcdabe.r4 (passr4_5 (a:=c) (b:=e) h8) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch334 g.paedcb.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_0 (a:=a) (b:=d) h3) (passf1_1 (a:=e) (b:=d) h9) (passf1_1 (a:=a) (b:=c) h1) (passf1_1 (a:=e) (b:=c) h8)
  · exact branch256 g.padbce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch294 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_0 (a:=d) (b:=e) h9)
theorem branch336 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact False.elim (tri3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8))
  · exact branch335 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch337 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch334 g.paedbc.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_0 (a:=a) (b:=d) h3) (passf1_1 (a:=e) (b:=d) h9) (passf1_1 (a:=a) (b:=b) h0) (passf1_1 (a:=e) (b:=b) h7)
  · exact branch256 g.padbce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch294 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_0 (a:=d) (b:=e) h9)
theorem branch338 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch334 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch336 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch337 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch339 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pcdabe.r4 (passr4_5 (a:=c) (b:=e) h8) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall43 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch338 g.pdcbae.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=d) (b:=e) h9)
  · exact branch294 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_0 (a:=d) (b:=e) h9)
theorem branch340 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch334 g.pbceda.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=e) h7) (passr1_1 (a:=c) (b:=e) h8) (passr1_1 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5)
  · exact branch339 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pbcade.r2 (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch341 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall7 g.pcbdae.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=e) h8) (passr3_3 (a:=d) (b:=e) h9) (passr3_5 (a:=a) (b:=e) h6))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch340 g.pdcbae.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_2 (a:=b) (b:=a) h0) (passf5_2 (a:=d) (b:=e) h9) (passf5_1 (a:=c) (b:=e) h8)
  · exact branch338 g.pdcbae.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=d) (b:=e) h9)
  · exact branch294 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_0 (a:=d) (b:=e) h9)
theorem branch342 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch294 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=e) (b:=c) h8)
  · exact branch334 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1)
  · exact branch341 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch343 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch342 g.pdcbae.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_2 (a:=b) (b:=a) h0) (passf5_2 (a:=d) (b:=e) h9) (passf5_2 (a:=c) (b:=e) h8)
  · exact branch338 g.pdcbae.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=d) (b:=e) h9)
  · exact branch294 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=c) (b:=b) h2) (passf5_0 (a:=d) (b:=e) h9)
theorem branch344 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch334 g.peacbd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0)
  · exact branch343 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch341 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch345 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch340 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch342 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch344 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch346 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.padcbe.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=c) (b:=b) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_3 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=e) h7))
  · exact branch256 g.pbcade.r2 (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch347 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch343 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch334 g.pcbead.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_1 (a:=c) (b:=a) h1) (passf4_1 (a:=b) (b:=a) h0)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch348 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch346 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch347 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch349 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch338 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch345 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch348 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch350 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch349 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pbcade.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=c) (b:=e) h8)
theorem branch351 (g : Table s a b c d e) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch334 g.padecb.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_0 (a:=a) (b:=e) h6) (passf1_1 (a:=d) (b:=e) h9) (passf1_1 (a:=a) (b:=c) h1) (passf1_1 (a:=d) (b:=c) h5)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r4 (passr4_5 (a:=c) (b:=d) h5) (passr4_2 (a:=e) (b:=d) h9)
  · exact branch256 g.padbce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch256 g.pcdabe.r3 (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=d) (b:=e) h9)
theorem branch352 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch351 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.pcdabe.r4 (passr4_0 (a:=c) (b:=b) h2) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=c) (b:=e) h8) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=b) (b:=e) h7))
theorem branch353 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch334 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch350 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch352 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch354 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall43 g.pdecba.f0 (passf0_0 (a:=d) (b:=e) h9) (passf0_1 (a:=e) (b:=c) h8) (passf0_2 (a:=c) (b:=b) h2) (passf0_2 (a:=d) (b:=a) h3) (passf0_1 (a:=e) (b:=a) h6) (passf0_3 (a:=b) (b:=a) h0))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r4 (passr4_5 (a:=c) (b:=d) h5) (passr4_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbdace.r2 (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch355 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch354 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch353 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_2 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch356 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch294 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=e) (b:=c) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch353 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_2 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch357 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch334 g.peacbd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch353 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_2 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch358 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch355 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch356 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch357 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch359 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch353 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_2 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch358 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_1 (a:=c) (b:=b) h2) (passr3_2 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
end Five
