import Plus.FiveTree04
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch200 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch183 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch190 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch194 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch0 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=a) (b:=e) h6)
  · exact branch199 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch201 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch200 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch49 g.pdebac.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=a) h3) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=b) (b:=a) h0) (passf4_5 (a:=d) (b:=c) h5) (passf4_5 (a:=e) (b:=c) h8) (passf4_4 (a:=b) (b:=c) h2)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch177 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=d) h3) (passf3_5 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7)
  · exact False.elim (wall39 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5))
theorem branch202 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall25 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=d) h3) (passf3_2 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_3 (a:=d) (b:=e) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch159 g.pbdace.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_2 (a:=d) (b:=c) h5) (passf1_5 (a:=b) (b:=e) h7) (passf1_5 (a:=d) (b:=e) h9)
  · exact False.elim (wall38 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch183 g.pdeabc.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=d) (b:=b) h4)
  · exact False.elim (wall30 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=e) (b:=c) h8) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=d) (b:=a) h3) (passf5_2 (a:=b) (b:=a) h0))
theorem branch203 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall75 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch159 g.pbdace.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_2 (a:=d) (b:=c) h5) (passf1_5 (a:=b) (b:=e) h7) (passf1_5 (a:=d) (b:=e) h9)
  · exact Residue.end49 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch183 g.pdeabc.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=d) (b:=b) h4)
  · exact branch77 g.pbcdae.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=d) (b:=e) h9)
theorem branch204 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch202 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch203 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall3 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall39 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5))
theorem branch205 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=d) h4))
  · exact False.elim (wall13 g.padcbe.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_3 (a:=c) (b:=b) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=b) (b:=e) h7))
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall3 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_2 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
  · exact False.elim (wall39 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5))
theorem branch206 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch201 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch204 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch159 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4)
  · exact branch205 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch207 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch159 g.padbce.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_2 (a:=d) (b:=c) h5) (passf1_5 (a:=a) (b:=e) h6) (passf1_5 (a:=d) (b:=e) h9)
  · exact False.elim (wall25 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch183 g.pdebac.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=d) (b:=a) h3)
  · exact False.elim (wall2 g.pdecab.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=a) h6) (passf5_1 (a:=d) (b:=b) h4) (passf5_1 (a:=e) (b:=b) h7) (passf5_5 (a:=a) (b:=b) h0))
theorem branch208 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch200 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_1 (a:=a) (b:=e) h6)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall40 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_5 (a:=a) (b:=e) h6) (passr3_5 (a:=c) (b:=d) h5) (passr3_4 (a:=b) (b:=d) h4))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch209 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch207 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch208 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch159 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4)
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch210 (g : Table s a b c d e) (h3 : R 1 a d) (h4 : R 1 b d) (h6 : R 4 a e) : Residue s := by
  exact branch183 g.pdaebc.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=e) (follow (p:=d) (q:=a) (r:=e) 4 h3 h6 g.first)) (passr4_0 (a:=a) (b:=e) h6) (passr4_0 (a:=d) (b:=b) h4)
theorem branch211 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall6 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact branch210 g.pedbca.r4 (passr4_1 (a:=e) (b:=c) h8) (passr4_1 (a:=d) (b:=c) h5) (passr4_4 (a:=e) (b:=a) h6)
  · exact branch210 g.pbedca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch177 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=d) h3) (passf3_5 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7)
  · exact branch210 g.pcabed.r4 (passr4_1 (a:=c) (b:=e) h8) (passr4_1 (a:=a) (b:=e) h6) (passr4_4 (a:=c) (b:=d) h5)
theorem branch212 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall11 g.pecadb.f3 (passf3_0 (a:=e) (b:=d) h9) (passf3_2 (a:=a) (b:=d) h3) (passf3_1 (a:=e) (b:=b) h7) (passf3_3 (a:=a) (b:=b) h0) (passf3_5 (a:=d) (b:=b) h4))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall0 g.pbadce.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_2 (a:=a) (b:=e) h6) (passf1_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact Residue.end51 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact Residue.end51 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_1 (a:=b) (b:=e) h7) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4) (passf0_4 (a:=c) (b:=d) h5) (passf0_4 (a:=e) (b:=d) h9)
theorem branch213 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall14 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch210 g.pedbca.r4 (passr4_1 (a:=e) (b:=c) h8) (passr4_1 (a:=d) (b:=c) h5) (passr4_4 (a:=e) (b:=a) h6)
  · exact branch210 g.pbedca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch212 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcabed.r4 (passr4_1 (a:=c) (b:=e) h8) (passr4_1 (a:=a) (b:=e) h6) (passr4_4 (a:=c) (b:=d) h5)
theorem branch214 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact branch211 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch177 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch210 g.pbacde.r0 (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=d) h3) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch213 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch215 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch183 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch206 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch209 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch210 g.pabcde.r0 (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch214 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch216 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch65 g.pacedb.r5 (passr5_1 (a:=c) (b:=d) h5) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch200 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5)
  · exact branch215 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch77 g.pabced.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=c) (b:=d) h5)
  · exact False.elim (wall2 g.pabecd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5))
theorem branch217 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall38 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pacebd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=c) (b:=d) h5) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall30 g.pedbca.f5 (passf5_0 (a:=e) (b:=d) h9) (passf5_0 (a:=d) (b:=b) h4) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
  · exact False.elim (wall25 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact branch210 g.pecbda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=a) h6)
  · exact branch216 g.pdebac.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=d) (b:=b) h4) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=a) h3) (passf5_1 (a:=e) (b:=a) h6)
theorem branch218 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall34 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_4 (a:=b) (b:=d) h4))
  · exact branch65 g.pcbade.r1 (passr1_1 (a:=b) (b:=d) h4) (passr1_1 (a:=c) (b:=e) h8) (passr1_4 (a:=b) (b:=e) h7)
  · exact branch210 g.pbedca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch210 g.pcabde.r0 (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=d) h3) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pbcaed.r4 (passr4_1 (a:=b) (b:=e) h7) (passr4_1 (a:=c) (b:=e) h8) (passr4_4 (a:=b) (b:=d) h4)
theorem branch219 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact branch216 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch217 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch158 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch218 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7)
theorem branch220 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pbaced.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=d) h5) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pacebd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=c) (b:=d) h5) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch210 g.pdaceb.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=a) (b:=e) h6) (passr1_4 (a:=d) (b:=b) h4)
  · exact False.elim (wall17 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=e) (b:=d) h9))
  · exact False.elim (wall23 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_2 (a:=e) (b:=d) h9))
  · exact branch210 g.pebcda.r1 (passr1_1 (a:=e) (b:=d) h9) (passr1_1 (a:=b) (b:=d) h4) (passr1_4 (a:=e) (b:=a) h6)
theorem branch221 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact branch195 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch210 g.pedcba.r4 (passr4_1 (a:=e) (b:=b) h7) (passr4_1 (a:=d) (b:=b) h4) (passr4_4 (a:=e) (b:=a) h6)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch158 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch218 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7)
theorem branch222 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch210 g.pbedac.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=e) (b:=a) h6) (passr2_4 (a:=b) (b:=c) h2)
  · exact branch219 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch220 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch210 g.pacbde.r0 (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch221 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch223 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact branch222 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5)
  · exact branch216 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4)
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact False.elim (wall3 g.pabecd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5))
  · exact False.elim (wall0 g.pabced.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5))
theorem branch224 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 4 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pabced.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=d) h4) (passf0_5 (a:=c) (b:=d) h5))
  · exact False.elim (wall13 g.pceabd.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_3 (a:=a) (b:=b) h0) (passf3_1 (a:=c) (b:=d) h5) (passf3_2 (a:=a) (b:=d) h3) (passf3_5 (a:=b) (b:=d) h4))
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch216 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=d) h5) (passr3_1 (a:=b) (b:=d) h4)
  · exact False.elim (wall4 g.pcbead.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=c) (b:=d) h5) (passr3_1 (a:=b) (b:=d) h4) (passr3_4 (a:=a) (b:=d) h3))
theorem branch225 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 5 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact False.elim (wall9 g.pdceab.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=d) (b:=a) h3) (passf4_2 (a:=d) (b:=b) h4) (passf4_1 (a:=c) (b:=b) h2) (passf4_4 (a:=a) (b:=b) h0))
  · exact branch224 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=d) h5) (passf3_4 (a:=b) (b:=d) h4)
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch223 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=d) h5) (passr3_2 (a:=b) (b:=d) h4)
  · exact False.elim (wall6 g.pcbead.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=c) (b:=d) h5) (passr3_2 (a:=b) (b:=d) h4) (passr3_4 (a:=a) (b:=d) h3))
theorem branch226 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch77 g.pcdaeb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=d) (b:=b) h4) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch216 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch223 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch77 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=d) (b:=b) h4) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch224 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_4 (a:=b) (b:=d) h4)
  · exact branch225 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_5 (a:=b) (b:=d) h4)
theorem branch227 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact False.elim (wall5 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4) (passf3_1 (a:=a) (b:=d) h3))
  · exact branch226 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=d) h5)
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch226 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pbaced.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=d) h3) (passr0_5 (a:=c) (b:=d) h5))
theorem branch228 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact branch227 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4)
  · exact branch226 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=d) h5)
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch226 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pbaced.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=d) h3) (passr0_5 (a:=c) (b:=d) h5))
theorem branch229 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 4 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pabced.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=d) h4) (passf0_5 (a:=c) (b:=d) h5))
  · exact branch226 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=d) h5)
  · exact branch210 g.pbdeca.r5 (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=d) (b:=c) h5) (passr5_4 (a:=b) (b:=a) h0)
  · exact branch226 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pbaced.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=d) h3) (passr0_5 (a:=c) (b:=d) h5))
theorem branch230 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 2 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch210 g.pbcead.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=d) h4)
  · exact branch227 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch228 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch77 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=d) (b:=b) h4) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch229 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3) (passr0_4 (a:=b) (b:=d) h4)
  · exact False.elim (wall0 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=d) h3) (passr0_5 (a:=b) (b:=d) h4))
theorem branch231 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) : Residue s := by
  rcases g.test3 with h3|h3|h3|h3|h3|h3
  · exact branch183 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3)
  · exact branch226 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3)
  · exact branch230 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3)
  · exact branch77 g.pbcdea.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=d) (b:=a) h3)
  · exact branch230 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=a) (b:=d) h3)
  · exact branch226 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=d) h3)
theorem branch232 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch231 g.pcdeab.r2 (passr2_0 (a:=c) (b:=d) h5) (passr2_0 (a:=c) (b:=e) h8) (passr2_0 (a:=d) (b:=e) h9)
  · exact Residue.end52 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch210 g.pebcda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=e) (b:=a) h6)
  · exact branch231 g.pcedab.r2 (passr2_0 (a:=c) (b:=e) h8) (passr2_0 (a:=c) (b:=d) h5) (passr2_0 (a:=e) (b:=d) h9)
theorem branch233 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall82 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact Residue.end53 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch210 g.pebcda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall11 g.pabcde.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch234 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch232 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch233 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch210 g.pebdca.r0 (passr0_1 (a:=e) (b:=c) h8) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch235 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdbaec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=b) (b:=e) h7) (passr1_4 (a:=d) (b:=c) h5)
  · exact Residue.end54 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch210 g.pebcda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=e) (b:=a) h6)
  · exact branch210 g.pecadb.r1 (passr1_1 (a:=e) (b:=d) h9) (passr1_1 (a:=c) (b:=d) h5) (passr1_4 (a:=e) (b:=b) h7)
theorem branch236 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdbaec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=b) (b:=e) h7) (passr1_4 (a:=d) (b:=c) h5)
  · exact Residue.end55 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch210 g.pebcda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=e) (b:=a) h6)
  · exact branch210 g.pecadb.r1 (passr1_1 (a:=e) (b:=d) h9) (passr1_1 (a:=c) (b:=d) h5) (passr1_4 (a:=e) (b:=b) h7)
theorem branch237 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch235 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch236 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch210 g.pebdca.r0 (passr0_1 (a:=e) (b:=c) h8) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch238 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdaeb.r2 (passr2_0 (a:=c) (b:=d) h5) (passr2_0 (a:=d) (b:=e) h9) (passr2_2 (a:=c) (b:=b) h2) (passr2_2 (a:=d) (b:=b) h4) (passr2_4 (a:=e) (b:=b) h7))
  · exact False.elim (wall118 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch210 g.pebcda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall11 g.pdcabe.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=b) (b:=e) h7))
theorem branch239 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdaeb.r2 (passr2_0 (a:=c) (b:=d) h5) (passr2_0 (a:=d) (b:=e) h9) (passr2_2 (a:=c) (b:=b) h2) (passr2_2 (a:=d) (b:=b) h4) (passr2_4 (a:=e) (b:=b) h7))
  · exact False.elim (cut2 g.paebcd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=e) (b:=d) h9))
  · exact branch210 g.pebcda.r0 (passr0_1 (a:=e) (b:=d) h9) (passr0_1 (a:=b) (b:=d) h4) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall11 g.pdcabe.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=b) (b:=e) h7))
end Five
