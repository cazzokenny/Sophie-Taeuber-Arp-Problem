import Plus.FiveTree03
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch160 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch74 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch158 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch159 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=b) (b:=d) h4) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch161 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 1 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch152 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch155 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch157 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch160 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch162 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (cut1 g.peabcd.r4 (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=e) (b:=c) h8) (passr4_0 (a:=e) (b:=d) h9))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall75 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall107 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch163 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact Residue.end36 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9)
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall75 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact branch159 g.pbeacd.f1 (passf1_0 (a:=b) (b:=e) h7) (passf1_2 (a:=e) (b:=c) h8) (passf1_5 (a:=b) (b:=d) h4) (passf1_5 (a:=e) (b:=d) h9)
theorem branch164 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pcbaed.f3 (passf3_0 (a:=c) (b:=e) h8) (passf3_2 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_3 (a:=a) (b:=d) h3) (passf3_5 (a:=e) (b:=d) h9))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall75 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch77 g.pabdce.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pabcde.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch165 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch162 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch163 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch164 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch77 g.pabcde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch166 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall109 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall1 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall10 g.pbedac.r2 (passr2_0 (a:=b) (b:=e) h7) (passr2_0 (a:=e) (b:=d) h9) (passr2_1 (a:=d) (b:=a) h3) (passr2_4 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8))
theorem branch167 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact Residue.end37 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9)
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end38 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact branch77 g.pbcdae.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=d) (b:=e) h9)
theorem branch168 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch166 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch167 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch159 g.pebdac.f5 (passf5_0 (a:=e) (b:=b) h7) (passf5_2 (a:=b) (b:=a) h0) (passf5_5 (a:=e) (b:=c) h8) (passf5_5 (a:=b) (b:=c) h2)
  · exact False.elim (wall3 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch169 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch165 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch168 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact False.elim (wall29 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_1 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6) (passr3_5 (a:=c) (b:=d) h5) (passr3_5 (a:=b) (b:=d) h4) (passr3_3 (a:=a) (b:=d) h3))
  · exact branch159 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_2 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=d) h5) (passr3_5 (a:=b) (b:=d) h4)
theorem branch170 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pecbad.f5 (passf5_0 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=e) (b:=d) h9) (passf5_3 (a:=b) (b:=d) h4) (passf5_5 (a:=a) (b:=d) h3))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall25 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall54 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=a) (b:=d) h3) (passf3_2 (a:=e) (b:=d) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch171 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall11 g.pecbad.f5 (passf5_0 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=e) (b:=d) h9) (passf5_3 (a:=b) (b:=d) h4) (passf5_5 (a:=a) (b:=d) h3))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end39 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall54 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=a) (b:=d) h3) (passf3_2 (a:=e) (b:=d) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch172 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch171 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch159 g.pebdac.f5 (passf5_0 (a:=e) (b:=b) h7) (passf5_2 (a:=b) (b:=a) h0) (passf5_5 (a:=e) (b:=c) h8) (passf5_5 (a:=b) (b:=c) h2)
  · exact False.elim (wall1 g.pbaedc.f2 (passf2_0 (a:=a) (b:=e) h6) (passf2_2 (a:=a) (b:=d) h3) (passf2_1 (a:=e) (b:=c) h8) (passf2_3 (a:=d) (b:=c) h5))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch173 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch170 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch172 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=b) (b:=e) h7) (passr3_5 (a:=a) (b:=e) h6) (passr3_5 (a:=b) (b:=d) h4))
  · exact branch159 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_2 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=d) h5) (passr3_5 (a:=b) (b:=d) h4)
theorem branch174 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pbadce.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=d) (b:=e) h9))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peacdb.r0 (passr0_0 (a:=e) (b:=d) h9) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=e) (b:=b) h7) (passr0_3 (a:=c) (b:=b) h2) (passr0_5 (a:=d) (b:=b) h4))
  · exact False.elim (cut1 g.peabcd.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_0 (a:=e) (b:=b) h7) (passr1_0 (a:=e) (b:=c) h8) (passr1_0 (a:=e) (b:=d) h9))
  · exact False.elim (wall98 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=b) (b:=e) h7) (passr3_1 (a:=a) (b:=e) h6) (passr3_5 (a:=c) (b:=d) h5) (passr3_5 (a:=b) (b:=d) h4) (passr3_3 (a:=a) (b:=d) h3) (passr3_5 (a:=e) (b:=d) h9))
theorem branch175 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall6 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch159 g.pebdac.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_2 (a:=b) (b:=a) h0) (passr1_5 (a:=e) (b:=c) h8) (passr1_5 (a:=b) (b:=c) h2)
  · exact branch174 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall6 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_4 (a:=e) (b:=a) h6))
theorem branch176 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall31 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=e) h7) (passf3_5 (a:=a) (b:=e) h6) (passf3_1 (a:=c) (b:=d) h5) (passf3_3 (a:=a) (b:=d) h3))
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch175 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch159 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_2 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=d) h5) (passr3_5 (a:=b) (b:=d) h4)
theorem branch177 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall4 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact branch77 g.pbcade.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=a) (b:=e) h6)
  · exact branch159 g.pebdac.f5 (passf5_0 (a:=e) (b:=b) h7) (passf5_2 (a:=b) (b:=a) h0) (passf5_5 (a:=e) (b:=c) h8) (passf5_5 (a:=b) (b:=c) h2)
  · exact False.elim (wall13 g.pcdabe.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_2 (a:=a) (b:=e) h6) (passr3_5 (a:=b) (b:=e) h7))
  · exact branch159 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8)
theorem branch178 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pabdce.r2 (passr2_0 (a:=b) (b:=d) h4) (passr2_2 (a:=b) (b:=e) h7) (passr2_5 (a:=d) (b:=e) h9))
  · exact branch77 g.pbcead.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peacdb.r0 (passr0_0 (a:=e) (b:=d) h9) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=e) (b:=b) h7) (passr0_3 (a:=c) (b:=b) h2) (passr0_5 (a:=d) (b:=b) h4))
  · exact False.elim (tri2 g.paebcd.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=c) h1) (passr5_2 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=d) h3) (passr5_2 (a:=e) (b:=d) h9))
  · exact Residue.end40 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9)
theorem branch179 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall3 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch159 g.pebdac.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_2 (a:=b) (b:=a) h0) (passr1_5 (a:=e) (b:=c) h8) (passr1_5 (a:=b) (b:=c) h2)
  · exact branch178 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8)
theorem branch180 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch177 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch179 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch159 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_2 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=d) h5) (passr3_5 (a:=b) (b:=d) h4)
theorem branch181 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch169 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch173 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch176 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch180 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch182 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch65 g.pacedb.r5 (passr5_1 (a:=c) (b:=d) h5) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch161 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5)
  · exact branch181 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch159 g.pdbeac.f5 (passf5_0 (a:=d) (b:=b) h4) (passf5_2 (a:=b) (b:=a) h0) (passf5_5 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2)
  · exact False.elim (wall12 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_5 (a:=c) (b:=d) h5) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=a) (b:=d) h3))
  · exact False.elim (wall0 g.pabced.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=d) h4) (passr0_5 (a:=c) (b:=d) h5))
theorem branch183 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch54 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4)
  · exact branch145 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch182 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch77 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=d) (b:=b) h4) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch182 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=b) (b:=d) h4)
  · exact branch159 g.pdbeca.f2 (passf2_0 (a:=d) (b:=b) h4) (passf2_2 (a:=b) (b:=c) h2) (passf2_5 (a:=d) (b:=a) h3) (passf2_5 (a:=b) (b:=a) h0)
theorem branch184 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall52 g.pabecd.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=e) (b:=c) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4) (passf0_3 (a:=e) (b:=d) h9) (passf0_5 (a:=c) (b:=d) h5))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact Residue.end45 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact Residue.end46 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
  · exact branch134 g.pdcabe.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=d) (b:=a) h3) (passf4_0 (a:=d) (b:=b) h4) (passf4_1 (a:=c) (b:=b) h2) (passf4_4 (a:=a) (b:=b) h0) (passf4_5 (a:=d) (b:=e) h9) (passf4_2 (a:=c) (b:=e) h8)
theorem branch185 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (cut2 g.pdeabc.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=c) h8))
  · exact branch184 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact False.elim (wall2 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch186 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pabced.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=d) h5) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall91 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall38 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
  · exact False.elim (wall39 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch187 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pabced.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=d) h5) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact Residue.end47 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact Residue.end48 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
  · exact False.elim (wall39 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch188 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact branch186 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch187 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch189 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=d) h4))
  · exact False.elim (wall13 g.padcbe.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_3 (a:=c) (b:=b) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=b) (b:=e) h7))
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact False.elim (wall6 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=c) (b:=e) h8) (passr3_2 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
theorem branch190 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch185 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch188 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch159 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4)
  · exact branch189 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch191 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall23 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall17 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
  · exact False.elim (wall2 g.pdecab.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=a) h6) (passf5_1 (a:=d) (b:=b) h4) (passf5_1 (a:=e) (b:=b) h7) (passf5_5 (a:=a) (b:=b) h0))
theorem branch192 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall1 g.pcabed.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_3 (a:=e) (b:=d) h9))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (cut1 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=e) (b:=c) h8) (passr5_0 (a:=e) (b:=d) h9))
  · exact False.elim (tri2 g.pdeabc.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_1 (a:=d) (b:=a) h3) (passr3_2 (a:=e) (b:=a) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_2 (a:=e) (b:=b) h7) (passr3_1 (a:=d) (b:=c) h5) (passr3_2 (a:=e) (b:=c) h8))
  · exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
  · exact branch77 g.pabdce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=d) (b:=e) h9)
theorem branch193 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch192 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch194 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch191 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch193 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch159 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4)
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch195 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall6 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact False.elim (wall3 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact False.elim (wall9 g.pecdab.r2 (passr2_0 (a:=e) (b:=c) h8) (passr2_0 (a:=e) (b:=a) h6) (passr2_2 (a:=e) (b:=b) h7) (passr2_1 (a:=c) (b:=b) h2) (passr2_4 (a:=a) (b:=b) h0))
theorem branch196 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall4 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact branch77 g.pbcade.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=a) (b:=e) h6)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch197 (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 5 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact False.elim (wall11 g.pecadb.f3 (passf3_0 (a:=e) (b:=d) h9) (passf3_2 (a:=a) (b:=d) h3) (passf3_1 (a:=e) (b:=b) h7) (passf3_3 (a:=a) (b:=b) h0) (passf3_5 (a:=d) (b:=b) h4))
  · exact branch77 g.pabecd.r2 (passr2_5 (a:=a) (b:=d) h3) (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall0 g.pbadce.f1 (passf1_0 (a:=a) (b:=d) h3) (passf1_2 (a:=a) (b:=e) h6) (passf1_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) h3) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
  · exact False.elim (cut1 g.peabcd.r2 (passr2_0 (a:=e) (b:=a) h6) (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=e) (b:=c) h8) (passr2_0 (a:=e) (b:=d) h9))
theorem branch198 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall14 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=d) h4))
  · exact branch77 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch183 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) h8)
  · exact branch159 g.pacbed.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=c) (b:=d) h5)
  · exact branch197 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8)
theorem branch199 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch77 g.pceadb.r4 (passr4_5 (a:=c) (b:=b) h2) (passr4_5 (a:=e) (b:=b) h7) (passr4_2 (a:=a) (b:=b) h0)
  · exact branch195 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch196 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch77 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_5 (a:=e) (b:=b) h7) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch159 g.pabced.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=a) (b:=d) h3) (passf0_5 (a:=b) (b:=d) h4)
  · exact branch198 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
end Five
