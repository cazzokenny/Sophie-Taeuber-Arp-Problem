import Plus.FiveTree02
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch120 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact branch118 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch119 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall11 g.pecdab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=d) (b:=b) h4) (passr1_5 (a:=a) (b:=b) h0))
theorem branch121 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  exact branch106 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_2 (a:=a) (b:=b) (follow (p:=a) (q:=e) (r:=b) 5 h6 h7 g.fifth))
theorem branch122 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch120 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch31 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=d) h5) (passf3_1 (a:=c) (b:=e) h8) (passf3_5 (a:=b) (b:=e) h7)
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch113 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch117 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
theorem branch123 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch120 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch77 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch113 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch117 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
theorem branch124 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch121 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch122 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch123 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch125 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch113 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch117 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch120 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch124 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch126 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pcebad.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_5 (a:=e) (b:=d) h9) (passr5_2 (a:=b) (b:=d) h4)
  · exact False.elim (wall69 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=e) h8) (passf3_2 (a:=a) (b:=e) h6) (passf3_5 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4) (passf3_4 (a:=e) (b:=d) h9))
  · exact False.elim (wall27 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch77 g.pbecad.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_5 (a:=e) (b:=d) h9) (passr2_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall8 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=d) (b:=c) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9) (passr0_3 (a:=c) (b:=e) h8))
theorem branch127 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch65 g.pbcaed.r0 (passr0_1 (a:=c) (b:=e) h8) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5)
  · exact False.elim (wall60 g.pedbac.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_5 (a:=e) (b:=c) h8) (passf4_3 (a:=d) (b:=c) h5) (passf4_4 (a:=b) (b:=c) h2))
  · exact branch126 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch77 g.pabcde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall35 g.padceb.f1 (passf1_0 (a:=d) (b:=c) h5) (passf1_0 (a:=a) (b:=e) h6) (passf1_2 (a:=c) (b:=e) h8) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=d) (b:=b) h4) (passf1_4 (a:=c) (b:=b) h2))
theorem branch128 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch65 g.pbcaed.r0 (passr0_1 (a:=c) (b:=e) h8) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5)
  · exact False.elim (wall60 g.pedbac.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_5 (a:=e) (b:=c) h8) (passf4_3 (a:=d) (b:=c) h5) (passf4_4 (a:=b) (b:=c) h2))
  · exact branch126 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall3 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall35 g.padceb.f1 (passf1_0 (a:=d) (b:=c) h5) (passf1_0 (a:=a) (b:=e) h6) (passf1_2 (a:=c) (b:=e) h8) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=d) (b:=b) h4) (passf1_4 (a:=c) (b:=b) h2))
theorem branch129 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch127 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch128 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pcbaed.r3 (passr3_1 (a:=b) (b:=e) h7) (passr3_1 (a:=c) (b:=d) h5) (passr3_4 (a:=b) (b:=d) h4)
  · exact branch31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch130 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pcebad.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_5 (a:=e) (b:=d) h9) (passr5_2 (a:=b) (b:=d) h4)
  · exact False.elim (cut1 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=e) (b:=c) h8) (passr5_0 (a:=e) (b:=d) h9))
  · exact False.elim (wall24 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_5 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pbecad.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_5 (a:=e) (b:=d) h9) (passr2_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch131 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch65 g.pbcaed.r0 (passr0_1 (a:=c) (b:=e) h8) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5)
  · exact branch130 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch74 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=a) (b:=e) h6) (passf3_5 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4)
  · exact False.elim (wall6 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch132 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall72 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7))
  · exact branch131 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pcbaed.r3 (passr3_1 (a:=b) (b:=e) h7) (passr3_1 (a:=c) (b:=d) h5) (passr3_4 (a:=b) (b:=d) h4)
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch133 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall28 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pcbaed.r3 (passr3_1 (a:=b) (b:=e) h7) (passr3_1 (a:=c) (b:=d) h5) (passr3_4 (a:=b) (b:=d) h4)
  · exact False.elim (wall11 g.pecdab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=d) (b:=b) h4) (passr1_5 (a:=a) (b:=b) h0))
theorem branch134 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pcebad.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_5 (a:=e) (b:=d) h9) (passr5_2 (a:=b) (b:=d) h4)
  · exact branch77 g.pbdace.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_5 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6)
  · exact False.elim (wall63 g.pcdbea.f4 (passf4_0 (a:=c) (b:=d) h5) (passf4_0 (a:=d) (b:=b) h4) (passf4_1 (a:=d) (b:=e) h9) (passf4_2 (a:=b) (b:=e) h7) (passf4_1 (a:=c) (b:=a) h1) (passf4_1 (a:=b) (b:=a) h0) (passf4_2 (a:=e) (b:=a) h6))
  · exact branch77 g.pbecad.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_5 (a:=e) (b:=d) h9) (passr2_2 (a:=c) (b:=d) h5)
  · exact branch77 g.padbce.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9) (passr0_2 (a:=b) (b:=e) h7)
theorem branch135 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pcebad.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_5 (a:=e) (b:=d) h9) (passr5_2 (a:=b) (b:=d) h4)
  · exact False.elim (wall0 g.pabdce.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_2 (a:=b) (b:=e) h7) (passf1_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact branch77 g.pbecad.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_5 (a:=e) (b:=d) h9) (passr2_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall74 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch136 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch134 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pcbaed.r3 (passr3_1 (a:=b) (b:=e) h7) (passr3_1 (a:=c) (b:=d) h5) (passr3_4 (a:=b) (b:=d) h4)
  · exact branch135 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch137 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 4 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch129 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch132 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch133 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch136 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch138 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch83 g.pedbac.f4 (passf4_0 (a:=e) (b:=d) h9) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0)
  · exact False.elim (wall11 g.pbaedc.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_2 (a:=e) (b:=d) h9) (passf1_1 (a:=b) (b:=c) h2) (passf1_3 (a:=e) (b:=c) h8) (passf1_5 (a:=d) (b:=c) h5))
  · exact False.elim (wall7 g.pbaedc.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_1 (a:=e) (b:=d) h9) (passf1_1 (a:=b) (b:=c) h2) (passf1_3 (a:=e) (b:=c) h8) (passf1_5 (a:=d) (b:=c) h5))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pcdeba.f5 (passf5_0 (a:=c) (b:=d) h5) (passf5_0 (a:=d) (b:=e) h9) (passf5_2 (a:=c) (b:=a) h1) (passf5_2 (a:=d) (b:=a) h3) (passf5_1 (a:=e) (b:=a) h6))
theorem branch139 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch138 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact False.elim (wall30 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8))
  · exact False.elim (wall31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8))
  · exact False.elim (wall32 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall2 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch140 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch139 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact False.elim (wall26 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_2 (a:=a) (b:=e) h6) (passf3_4 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pabcde.r0 (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall14 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7))
theorem branch141 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall2 g.pdcbea.r2 (passr2_0 (a:=d) (b:=c) h5) (passr2_0 (a:=c) (b:=e) h8) (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=c) (b:=a) h1) (passr2_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall2 g.pebadc.f1 (passf1_0 (a:=e) (b:=b) h7) (passf1_0 (a:=b) (b:=d) h4) (passf1_1 (a:=e) (b:=c) h8) (passf1_1 (a:=b) (b:=c) h2) (passf1_5 (a:=d) (b:=c) h5))
  · exact branch0 g.pebacd.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_0 (a:=e) (b:=a) h6) (passr1_0 (a:=e) (b:=c) h8) (passr1_0 (a:=b) (b:=d) h4)
  · exact False.elim (wall9 g.pcdaeb.f5 (passf5_0 (a:=c) (b:=d) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=c) (b:=b) h2) (passf5_1 (a:=d) (b:=b) h4) (passf5_4 (a:=e) (b:=b) h7))
theorem branch142 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall43 g.peacdb.f1 (passf1_0 (a:=e) (b:=a) h6) (passf1_1 (a:=a) (b:=c) h1) (passf1_2 (a:=c) (b:=d) h5) (passf1_2 (a:=e) (b:=b) h7) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=d) (b:=b) h4))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch141 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall14 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7))
theorem branch143 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact False.elim (wall28 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6) (passf3_4 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact False.elim (wall34 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7))
  · exact False.elim (wall14 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7))
theorem branch144 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 5 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch140 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact False.elim (wall10 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_4 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4))
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch142 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch143 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch145 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch55 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=d) h5)
  · exact branch83 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5)
  · exact branch106 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch125 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5)
  · exact branch137 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5)
  · exact branch144 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5)
theorem branch146 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall14 g.pedcba.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=d) (b:=b) h4) (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=d) (b:=a) h3))
  · exact False.elim (wall30 g.pedbca.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
  · exact False.elim (wall25 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall105 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch147 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall14 g.pedcba.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=d) (b:=b) h4) (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=d) (b:=a) h3))
  · exact False.elim (wall30 g.pedbca.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
  · exact False.elim (wall25 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall68 g.pdecba.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=c) h8) (passf5_1 (a:=e) (b:=b) h7) (passf5_2 (a:=c) (b:=b) h2) (passf5_2 (a:=d) (b:=a) h3) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch148 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall14 g.pedcba.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=d) (b:=b) h4) (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=d) (b:=a) h3))
  · exact False.elim (wall30 g.pedbca.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
  · exact False.elim (wall25 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pdbace.r4 (passr4_0 (a:=d) (b:=c) h5) (passr4_2 (a:=a) (b:=c) h1) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=c) (b:=e) h8))
theorem branch149 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch146 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch147 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch148 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch65 g.pacbde.r0 (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall7 g.pdaebc.f5 (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_3 (a:=e) (b:=c) h8) (passf5_5 (a:=b) (b:=c) h2))
theorem branch150 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall14 g.pedcba.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=d) (b:=b) h4) (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=d) (b:=a) h3))
  · exact False.elim (wall30 g.pedbca.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
  · exact False.elim (wall25 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact False.elim (wall68 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_2 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_2 (a:=e) (b:=d) h9))
  · exact False.elim (wall39 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch151 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 0 b c) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 4 b e) : Residue s := by
  exact False.elim (wall11 g.pdeacb.r4 (passr4_0 (a:=d) (b:=c) h5) (passr4_2 (a:=a) (b:=c) h1) (passr4_1 (a:=d) (b:=b) h4) (passr4_3 (a:=a) (b:=b) (follow (p:=a) (q:=e) (r:=b) 1 h6 h7 g.fifth)) (passr4_5 (a:=c) (b:=b) h2))
theorem branch152 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch149 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch150 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch151 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch153 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall14 g.pedcba.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=d) (b:=b) h4) (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=d) (b:=a) h3))
  · exact branch0 g.pedacb.r5 (passr5_0 (a:=e) (b:=d) h9) (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=c) h8) (passr5_0 (a:=d) (b:=b) h4)
  · exact False.elim (wall17 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact False.elim (wall23 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_2 (a:=e) (b:=d) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch154 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch153 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch33 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4)
  · exact False.elim (wall2 g.pdcbea.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=c) (b:=a) h1) (passf4_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch155 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch33 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch154 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=b) (b:=e) h7) (passr3_5 (a:=a) (b:=e) h6) (passr3_5 (a:=b) (b:=d) h4))
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch156 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall7 g.pdaecb.r4 (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=e) (b:=c) h8) (passr4_1 (a:=d) (b:=b) h4) (passr4_3 (a:=e) (b:=b) h7) (passr4_5 (a:=c) (b:=b) h2))
  · exact branch145 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8) (passr3_1 (a:=b) (b:=e) h7)
  · exact False.elim (wall12 g.pdceab.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_5 (a:=d) (b:=b) h4) (passf4_1 (a:=c) (b:=b) h2) (passf4_3 (a:=e) (b:=b) h7))
  · exact False.elim (wall11 g.pebdac.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=c) h8) (passr1_3 (a:=d) (b:=c) h5) (passr1_5 (a:=a) (b:=c) h1))
theorem branch157 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall10 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch156 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall6 g.pdbcea.f5 (passf5_0 (a:=d) (b:=b) h4) (passf5_0 (a:=b) (b:=e) h7) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=b) (b:=a) h0) (passf5_4 (a:=e) (b:=a) h6))
theorem branch158 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h4 : R 2 b d) (h5 : R 1 c d) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall7 g.pdaecb.r4 (passr4_0 (a:=d) (b:=c) h5) (passr4_1 (a:=e) (b:=c) h8) (passr4_1 (a:=d) (b:=b) h4) (passr4_3 (a:=e) (b:=b) h7) (passr4_5 (a:=c) (b:=b) h2))
  · exact branch145 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8) (passr3_1 (a:=b) (b:=e) h7)
  · exact False.elim (wall12 g.pdceab.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_5 (a:=d) (b:=b) h4) (passf4_1 (a:=c) (b:=b) h2) (passf4_3 (a:=e) (b:=b) h7))
  · exact False.elim (wall8 g.pdbaec.f5 (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=b) (b:=e) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_3 (a:=e) (b:=c) h8))
theorem branch159 (g : Table s a b c d e) (h0 : R 0 a b) (h4 : R 2 b d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  exact branch145 g.pebdac.r2 (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=e) (b:=d) (follow (p:=e) (q:=b) (r:=d) 2 h7 h4 g.second)) (passr2_0 (a:=b) (b:=d) h4) (passr2_0 (a:=e) (b:=a) h6) (passr2_1 (a:=b) (b:=a) h0)
end Five
