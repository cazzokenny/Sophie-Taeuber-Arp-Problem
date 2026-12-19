import Plus.FiveTree01
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch80 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 5 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pbcead.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_5 (a:=c) (b:=d) h5) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall0 g.pabdce.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_2 (a:=b) (b:=e) h7) (passf1_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact Residue.end23 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (cut1 g.peabcd.r2 (passr2_0 (a:=e) (b:=a) h6) (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=e) (b:=c) h8) (passr2_0 (a:=e) (b:=d) h9))
theorem branch81 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch77 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch78 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch79 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch80 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8)
theorem branch82 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch64 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_3 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch74 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch76 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch81 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch83 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch66 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch70 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch65 g.pcadeb.r2 (passr2_1 (a:=a) (b:=e) h6) (passr2_1 (a:=c) (b:=b) h2) (passr2_4 (a:=a) (b:=b) h0)
  · exact branch73 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch82 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch84 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch83 g.pedbac.f4 (passf4_0 (a:=e) (b:=d) h9) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0)
  · exact False.elim (wall63 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall52 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=d) (b:=c) h5) (passf0_5 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7) (passf0_3 (a:=d) (b:=e) h9) (passf0_5 (a:=c) (b:=e) h8))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch85 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch83 g.pedbac.f4 (passf4_0 (a:=e) (b:=d) h9) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0)
  · exact Residue.end24 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact Residue.end25 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall65 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch86 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch83 g.pedbac.f4 (passf4_0 (a:=e) (b:=d) h9) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0)
  · exact False.elim (wall67 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=e) h8) (passf3_2 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4) (passf3_4 (a:=e) (b:=d) h9))
  · exact Residue.end26 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pabcde.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch87 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch84 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch85 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch86 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch77 g.pabcde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch88 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall66 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch45 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=a) (b:=c) h1) (passf0_1 (a:=d) (b:=c) h5) (passf0_5 (a:=a) (b:=e) h6) (passf0_4 (a:=b) (b:=e) h7) (passf0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall48 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=d) (b:=c) h5) (passf0_5 (a:=a) (b:=e) h6) (passf0_4 (a:=b) (b:=e) h7) (passf0_3 (a:=d) (b:=e) h9) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch89 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall66 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch45 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=a) (b:=c) h1) (passf0_1 (a:=d) (b:=c) h5) (passf0_5 (a:=a) (b:=e) h6) (passf0_4 (a:=b) (b:=e) h7) (passf0_4 (a:=d) (b:=e) h9)
  · exact Residue.end27 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall65 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch90 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall66 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch45 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=a) (b:=c) h1) (passf0_1 (a:=d) (b:=c) h5) (passf0_5 (a:=a) (b:=e) h6) (passf0_4 (a:=b) (b:=e) h7) (passf0_4 (a:=d) (b:=e) h9)
  · exact Residue.end28 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pabcde.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch91 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch88 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch89 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch90 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall3 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch92 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch87 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch91 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pabcde.r0 (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch93 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (wall68 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall25 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall9 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch94 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact branch0 g.pedabc.r5 (passr5_0 (a:=e) (b:=d) h9) (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=d) (b:=c) h5)
  · exact Residue.end29 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall55 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_1 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_3 (a:=a) (b:=d) h3) (passf3_2 (a:=e) (b:=d) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch95 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch94 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch83 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_1 (a:=a) (b:=e) h6)
  · exact False.elim (wall1 g.pbaedc.f2 (passf2_0 (a:=a) (b:=e) h6) (passf2_2 (a:=a) (b:=d) h3) (passf2_1 (a:=e) (b:=c) h8) (passf2_3 (a:=d) (b:=c) h5))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch96 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch93 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch95 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact False.elim (wall2 g.pdbcea.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=b) (b:=e) h7) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch97 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall6 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch83 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8) (passr3_1 (a:=b) (b:=e) h7) (passr3_1 (a:=a) (b:=e) h6)
  · exact branch0 g.pebacd.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_0 (a:=e) (b:=a) h6) (passr1_0 (a:=e) (b:=c) h8) (passr1_0 (a:=b) (b:=d) h4)
  · exact False.elim (wall6 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_4 (a:=e) (b:=a) h6))
theorem branch98 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall31 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_5 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_3 (a:=a) (b:=d) h3))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch97 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall11 g.pecdab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=d) (b:=b) h4) (passr1_5 (a:=a) (b:=b) h0))
theorem branch99 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pbdeca.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact branch65 g.padbce.r4 (passr4_1 (a:=d) (b:=c) h5) (passr4_1 (a:=a) (b:=e) h6) (passr4_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall27 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_3 (a:=e) (b:=d) h9))
  · exact False.elim (wall69 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact branch77 g.padbce.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9) (passr0_2 (a:=b) (b:=e) h7)
theorem branch100 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) : Residue s := by
  exact Residue.end30 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) (follow (p:=d) (q:=b) (r:=e) 4 h4 h7 g.second))
theorem branch101 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall3 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch100 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch45 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall3 g.pdbaec.r4 (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=b) (b:=e) h7) (passr4_1 (a:=d) (b:=c) h5) (passr4_2 (a:=b) (b:=c) h2) (passr4_4 (a:=e) (b:=c) h8))
theorem branch102 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pbdeca.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact branch65 g.padbce.r4 (passr4_1 (a:=d) (b:=c) h5) (passr4_1 (a:=a) (b:=e) h6) (passr4_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact Residue.end31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact Residue.end32 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9)
theorem branch103 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pbdeca.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact branch65 g.padbce.r4 (passr4_1 (a:=d) (b:=c) h5) (passr4_1 (a:=a) (b:=e) h6) (passr4_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact Residue.end33 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact Residue.end34 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9)
theorem branch104 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch77 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch102 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch103 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch0 g.pecabd.r2 (passr2_0 (a:=e) (b:=c) h8) (passr2_0 (a:=e) (b:=a) h6) (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=c) (b:=d) h5)
theorem branch105 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch99 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch101 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch104 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch106 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch92 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch96 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch98 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch105 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch107 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch83 g.pedbac.f4 (passf4_0 (a:=e) (b:=d) h9) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0)
  · exact False.elim (wall11 g.peabcd.r4 (passr4_0 (a:=e) (b:=c) h8) (passr4_2 (a:=b) (b:=c) h2) (passr4_1 (a:=e) (b:=d) h9) (passr4_3 (a:=b) (b:=d) h4) (passr4_5 (a:=c) (b:=d) h5))
  · exact branch0 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch31 g.padcbe.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=c) h5) (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9)
theorem branch108 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch83 g.pedbac.f4 (passf4_0 (a:=e) (b:=d) h9) (passf4_0 (a:=e) (b:=b) h7) (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=e) (b:=a) h6) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0)
  · exact Residue.end35 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact branch0 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch31 g.padcbe.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=c) h5) (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9)
theorem branch109 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch107 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch108 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch77 g.pabcde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch110 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch0 g.pedacb.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=c) h8) (passr4_0 (a:=d) (b:=b) h4)
  · exact False.elim (wall11 g.peabcd.r4 (passr4_0 (a:=e) (b:=c) h8) (passr4_2 (a:=b) (b:=c) h2) (passr4_1 (a:=e) (b:=d) h9) (passr4_3 (a:=b) (b:=d) h4) (passr4_5 (a:=c) (b:=d) h5))
  · exact branch0 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pacdbe.f3 (passf3_0 (a:=c) (b:=d) h5) (passf3_2 (a:=c) (b:=e) h8) (passf3_5 (a:=d) (b:=e) h9))
  · exact branch31 g.padcbe.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=c) h5) (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9)
theorem branch111 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch45 g.pcadbe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_5 (a:=c) (b:=e) h8) (passr3_4 (a:=a) (b:=e) h6) (passr3_4 (a:=d) (b:=e) h9)
  · exact False.elim (tri2 g.paebcd.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_1 (a:=a) (b:=b) h0) (passf1_2 (a:=e) (b:=b) h7) (passf1_1 (a:=a) (b:=c) h1) (passf1_2 (a:=e) (b:=c) h8) (passf1_1 (a:=a) (b:=d) h3) (passf1_2 (a:=e) (b:=d) h9))
  · exact branch0 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=e) h9)
  · exact branch31 g.pcdabe.f3 (passf3_0 (a:=c) (b:=d) h5) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=d) (b:=a) h3) (passf3_0 (a:=c) (b:=b) h2) (passf3_1 (a:=c) (b:=e) h8) (passf3_5 (a:=d) (b:=e) h9)
  · exact branch31 g.padcbe.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=c) h5) (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9)
theorem branch112 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch110 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch111 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch31 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=d) h5) (passr3_1 (a:=c) (b:=e) h8) (passr3_5 (a:=b) (b:=e) h7)
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch113 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch109 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch112 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch65 g.pabcde.r0 (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch114 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (wall104 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=d) (b:=e) h9))
  · exact branch0 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall9 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch115 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (cut1 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=e) (b:=c) h8) (passr5_0 (a:=e) (b:=d) h9))
  · exact branch0 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=e) h9)
  · exact branch31 g.pcdabe.f3 (passf3_0 (a:=c) (b:=d) h5) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=d) (b:=a) h3) (passf3_0 (a:=c) (b:=b) h2) (passf3_1 (a:=c) (b:=e) h8) (passf3_5 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch116 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch115 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch113 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch117 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch114 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch116 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact False.elim (wall2 g.pdbcea.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=b) (b:=e) h7) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch118 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 4 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall2 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_5 (a:=a) (b:=e) h6))
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch113 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch117 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
theorem branch119 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact branch31 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=d) h5) (passf3_1 (a:=c) (b:=e) h8) (passf3_5 (a:=b) (b:=e) h7)
  · exact branch0 g.pcbdea.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=b) (b:=a) h0)
  · exact branch113 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8)
  · exact branch117 g.pcdabe.r3 (passr3_0 (a:=c) (b:=d) h5) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_2 (a:=c) (b:=e) h8)
end Five
