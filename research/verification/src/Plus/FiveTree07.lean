import Plus.FiveTree06
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch280 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pecbad.f5 (passf5_0 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=e) (b:=d) h9) (passf5_3 (a:=b) (b:=d) h4) (passf5_5 (a:=a) (b:=d) h3))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (cut2 g.paebcd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=e) (b:=d) h9))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch281 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch275 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch280 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch278 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch282 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch276 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch279 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch281 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch283 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact branch256 g.padbce.r5 (passr5_5 (a:=a) (b:=e) h6) (passr5_2 (a:=d) (b:=e) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch274 g.pcbeda.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_0 (a:=c) (b:=d) h5) (passf4_2 (a:=b) (b:=d) h4) (passf4_4 (a:=e) (b:=d) h9) (passf4_1 (a:=c) (b:=a) h1)
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pebcad.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=c) (b:=a) h1) (passr1_1 (a:=e) (b:=d) h9) (passr1_3 (a:=c) (b:=d) h5) (passr1_5 (a:=a) (b:=d) h3))
theorem branch284 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 4 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact False.elim (wall1 g.pdaebc.r4 (passr4_0 (a:=a) (b:=e) h6) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=e) (b:=c) h8) (passr4_3 (a:=b) (b:=c) h2))
  · exact branch280 g.pacbde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=c) (b:=d) h5) (passf0_4 (a:=b) (b:=d) h4) (passf0_2 (a:=a) (b:=e) h6) (passf0_3 (a:=c) (b:=e) h8) (passf0_3 (a:=b) (b:=e) h7)
  · exact branch283 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall44 g.pbacde.f2 (passf2_0 (a:=b) (b:=d) h4) (passf2_2 (a:=a) (b:=d) h3) (passf2_4 (a:=c) (b:=d) h5) (passf2_5 (a:=b) (b:=e) h7) (passf2_4 (a:=a) (b:=e) h6) (passf2_3 (a:=c) (b:=e) h8))
theorem branch285 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r5 (passr5_5 (a:=a) (b:=e) h6) (passr5_2 (a:=b) (b:=e) h7)
  · exact branch278 g.pacbde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=c) (b:=d) h5) (passf0_4 (a:=b) (b:=d) h4) (passf0_2 (a:=a) (b:=e) h6) (passf0_4 (a:=b) (b:=e) h7)
  · exact branch284 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch286 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 1 b e) (h8 : R 5 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pacbed.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_2 (a:=b) (b:=e) h7) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=b) (b:=d) h4) (passr5_5 (a:=e) (b:=d) h9))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall7 g.pacdbe.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_1 (a:=d) (b:=b) h4) (passf0_1 (a:=a) (b:=e) h6) (passf0_3 (a:=d) (b:=e) h9) (passf0_5 (a:=b) (b:=e) h7))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch278 g.pecadb.r2 (passr2_0 (a:=e) (b:=c) h8) (passr2_0 (a:=e) (b:=a) h6) (passr2_0 (a:=e) (b:=d) h9) (passr2_2 (a:=c) (b:=d) h5) (passr2_4 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=b) h7) (passr2_4 (a:=a) (b:=b) h0)
theorem branch287 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.padcbe.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=c) (b:=b) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_3 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=e) h7))
  · exact branch256 g.pbcade.r2 (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch286 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8)
theorem branch288 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall8 g.padcbe.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=d) (b:=b) h4) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=d) (b:=e) h9) (passf0_3 (a:=b) (b:=e) h7))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch274 g.pcbeda.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_0 (a:=c) (b:=d) h5) (passf4_2 (a:=b) (b:=d) h4) (passf4_4 (a:=e) (b:=d) h9) (passf4_1 (a:=c) (b:=a) h1)
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch264 g.pcdbea.r4 (passr4_0 (a:=c) (b:=d) h5) (passr4_0 (a:=c) (b:=b) h2) (passr4_1 (a:=d) (b:=b) h4) (passr4_0 (a:=c) (b:=e) h8) (passr4_1 (a:=d) (b:=e) h9)
theorem branch289 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch272 g.pacbde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=c) (b:=d) h5) (passf0_4 (a:=b) (b:=d) h4) (passf0_1 (a:=a) (b:=e) h6) (passf0_3 (a:=c) (b:=e) h8) (passf0_3 (a:=b) (b:=e) h7)
  · exact branch288 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch286 g.pcbade.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=d) h5) (passf4_2 (a:=b) (b:=d) h4) (passf4_4 (a:=a) (b:=d) h3) (passf4_5 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_5 (a:=a) (b:=e) h6)
theorem branch290 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch287 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch289 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch291 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch274 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch282 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch285 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch290 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch292 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch264 g.padbce.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=a) (b:=b) h0) (passf0_1 (a:=d) (b:=b) h4) (passf0_0 (a:=a) (b:=c) h1) (passf0_1 (a:=d) (b:=c) h5)
  · exact branch256 g.pacbed.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=c) (b:=d) h5)
  · exact branch291 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5)
  · exact branch256 g.pbcaed.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=c) (b:=d) h5)
theorem branch293 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 5 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch256 g.padbec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbdaec.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=d) (b:=c) h5)
  · exact branch256 g.pbcaed.r0 (passr0_5 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch256 g.pacbed.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=c) (b:=d) h5)
  · exact branch292 g.padcbe.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=d) (b:=c) h5) (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=d) (b:=b) h4)
  · exact branch292 g.pacdbe.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=c) (b:=d) h5) (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=c) (b:=b) h2)
theorem branch294 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch210 g.pbcead.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=d) h4)
  · exact branch264 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch292 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch256 g.pabced.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=b) (b:=d) h4)
  · exact branch256 g.pcdaeb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=d) (b:=b) h4)
  · exact branch293 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_5 (a:=b) (b:=d) h4)
theorem branch295 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall120 g.paecbd.f0 (passf0_1 (a:=e) (b:=c) h8) (passf0_0 (a:=a) (b:=b) h0) (passf0_1 (a:=e) (b:=b) h7) (passf0_2 (a:=c) (b:=b) h2) (passf0_5 (a:=a) (b:=d) h3) (passf0_3 (a:=e) (b:=d) h9) (passf0_4 (a:=c) (b:=d) h5) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end70 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.pbdace.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=d) (b:=e) h9)
theorem branch296 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pcdabe.r4 (passr4_5 (a:=c) (b:=e) h8) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end71 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.pbdace.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=d) (b:=e) h9)
theorem branch297 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch295 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch296 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch298 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall118 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pdcabe.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=b) (b:=e) h7))
theorem branch299 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch294 g.pebcda.r0 (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=e) (b:=c) h8) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pdcabe.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=b) (b:=e) h7))
theorem branch300 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch298 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch299 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch301 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbcade.r0 (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall8 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8))
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch302 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch297 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch300 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch301 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch303 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch302 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch304 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall43 g.pdcbae.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_1 (a:=c) (b:=b) h2) (passf5_2 (a:=b) (b:=a) h0) (passf5_2 (a:=d) (b:=e) h9) (passf5_1 (a:=c) (b:=e) h8) (passf5_3 (a:=a) (b:=e) h6))
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch305 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch294 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=e) (b:=c) h8)
  · exact branch303 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch304 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch306 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end72 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch307 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch294 g.pebcda.r0 (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=e) (b:=c) h8) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch308 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch306 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch307 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch304 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch309 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch305 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch308 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pabcde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=b) (b:=e) h7)
theorem branch310 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact branch304 g.pcbead.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_1 (a:=b) (b:=e) h7) (passf4_1 (a:=c) (b:=a) h1) (passf4_1 (a:=b) (b:=a) h0) (passf4_2 (a:=e) (b:=a) h6) (passf4_2 (a:=c) (b:=d) h5) (passf4_4 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact Residue.end73 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9)
theorem branch311 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch310 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch309 g.pcbead.f4 (passf4_0 (a:=c) (b:=b) h2) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=b) (b:=e) h7) (passf4_1 (a:=c) (b:=a) h1) (passf4_1 (a:=b) (b:=a) h0) (passf4_2 (a:=e) (b:=a) h6) (passf4_2 (a:=c) (b:=d) h5)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch312 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall11 g.pecadb.f3 (passf3_0 (a:=e) (b:=d) h9) (passf3_2 (a:=a) (b:=d) h3) (passf3_1 (a:=e) (b:=b) h7) (passf3_3 (a:=a) (b:=b) h0) (passf3_5 (a:=d) (b:=b) h4))
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall1 g.pabecd.r5 (passr5_0 (a:=b) (b:=e) h7) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9) (passr5_3 (a:=c) (b:=d) h5))
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch294 g.pebadc.r2 (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=e) (b:=a) h6) (passr2_1 (a:=b) (b:=a) h0) (passr2_0 (a:=e) (b:=d) h9)
theorem branch313 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbcdea.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=d) h5) (passr1_0 (a:=b) (b:=e) h7)
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch311 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch312 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch314 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch302 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch309 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r5 (passr5_5 (a:=d) (b:=a) h3) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch313 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch315 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch314 g.padecb.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_0 (a:=a) (b:=e) h6) (passf1_1 (a:=d) (b:=e) h9) (passf1_1 (a:=a) (b:=c) h1) (passf1_1 (a:=d) (b:=c) h5) (passf1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch314 g.pedbac.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=b) h4) (passf5_1 (a:=e) (b:=a) h6) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=b) (b:=a) h0)
  · exact branch256 g.pceabd.r4 (passr4_5 (a:=c) (b:=d) h5) (passr4_2 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact branch256 g.pbdace.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=d) (b:=e) h9)
theorem branch316 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch315 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pbcade.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=c) (b:=e) h8)
theorem branch317 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.pbdace.r4 (passr4_5 (a:=b) (b:=e) h7) (passr4_2 (a:=d) (b:=e) h9)
  · exact branch256 g.paebcd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peacbd.f0 (passf0_0 (a:=e) (b:=b) h7) (passf0_2 (a:=c) (b:=b) h2) (passf0_1 (a:=e) (b:=d) h9) (passf0_3 (a:=c) (b:=d) h5) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch256 g.pceabd.r4 (passr4_5 (a:=c) (b:=d) h5) (passr4_2 (a:=e) (b:=d) h9)
  · exact branch294 g.pdbaec.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pdcabe.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=b) (b:=e) h7))
theorem branch318 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbcade.r0 (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch294 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_1 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.padceb.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_2 (a:=c) (b:=e) h8) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=c) (b:=b) h2) (passf1_5 (a:=e) (b:=b) h7))
theorem branch319 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch294 g.pbdcea.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_0 (a:=b) (b:=c) h2) (passf1_1 (a:=d) (b:=c) h5) (passf1_0 (a:=b) (b:=e) h7)
  · exact branch316 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch317 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch318 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
end Five
