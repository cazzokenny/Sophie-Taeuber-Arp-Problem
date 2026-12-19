import Plus.FiveTree05
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch240 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch238 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch239 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch210 g.pebdca.r0 (passr0_1 (a:=e) (b:=c) h8) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch241 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pabcde.f1 (passf1_0 (a:=b) (b:=c) h2) (passf1_2 (a:=b) (b:=e) h7) (passf1_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall8 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8))
  · exact branch210 g.pebdca.r0 (passr0_1 (a:=e) (b:=c) h8) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall5 g.pdceba.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_1 (a:=e) (b:=a) h6))
theorem branch242 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact branch234 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch237 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch240 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch77 g.pcdeab.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_5 (a:=d) (b:=b) h4) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch241 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch243 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdabec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=a) (b:=e) h6) (passr1_4 (a:=d) (b:=c) h5)
  · exact False.elim (wall43 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall43 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=b) (b:=c) h2) (passr5_2 (a:=e) (b:=d) h9) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=c) (b:=d) h5))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch244 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdabec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=a) (b:=e) h6) (passr1_4 (a:=d) (b:=c) h5)
  · exact branch242 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_0 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=c) h1) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9)
  · exact False.elim (wall43 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=b) (b:=c) h2) (passr5_2 (a:=e) (b:=d) h9) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=c) (b:=d) h5))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch245 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdabec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=a) (b:=e) h6) (passr1_4 (a:=d) (b:=c) h5)
  · exact Residue.end56 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall43 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=b) (b:=c) h2) (passr5_2 (a:=e) (b:=d) h9) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=c) (b:=d) h5))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch246 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch244 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch245 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall1 g.pbaedc.f2 (passf2_0 (a:=a) (b:=e) h6) (passf2_2 (a:=a) (b:=d) h3) (passf2_1 (a:=e) (b:=c) h8) (passf2_3 (a:=d) (b:=c) h5))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch247 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdabec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=a) (b:=e) h6) (passr1_4 (a:=d) (b:=c) h5)
  · exact Residue.end57 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall43 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=b) (b:=c) h2) (passr5_2 (a:=e) (b:=d) h9) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=c) (b:=d) h5))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch248 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdabec.r1 (passr1_1 (a:=d) (b:=e) h9) (passr1_1 (a:=a) (b:=e) h6) (passr1_4 (a:=d) (b:=c) h5)
  · exact False.elim (cut2 g.paebcd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=e) (b:=d) h9))
  · exact False.elim (wall43 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=b) (b:=c) h2) (passr5_2 (a:=e) (b:=d) h9) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=c) (b:=d) h5))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch249 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch247 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch248 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall1 g.pbaedc.f2 (passf2_0 (a:=a) (b:=e) h6) (passf2_2 (a:=a) (b:=d) h3) (passf2_1 (a:=e) (b:=c) h8) (passf2_3 (a:=d) (b:=c) h5))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch250 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact branch243 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch246 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch249 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch77 g.pcdeab.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_5 (a:=d) (b:=b) h4) (passr5_2 (a:=e) (b:=b) h7)
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch251 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall1 g.pcaebd.r4 (passr4_0 (a:=a) (b:=e) h6) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=e) (b:=d) h9) (passr4_3 (a:=b) (b:=d) h4))
  · exact False.elim (cut2 g.paebcd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=e) (b:=d) h9))
  · exact Residue.end58 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall43 g.padcbe.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=d) (b:=c) h5) (passf0_2 (a:=c) (b:=b) h2) (passf0_2 (a:=a) (b:=e) h6) (passf0_1 (a:=d) (b:=e) h9) (passf0_3 (a:=b) (b:=e) h7))
theorem branch252 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch210 g.pdbcae.r2 (passr2_1 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=d) (b:=e) h9)
  · exact branch210 g.pdcabe.r3 (passr3_1 (a:=d) (b:=b) h4) (passr3_1 (a:=c) (b:=b) h2) (passr3_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall1 g.pcaebd.r4 (passr4_0 (a:=a) (b:=e) h6) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=e) (b:=d) h9) (passr4_3 (a:=b) (b:=d) h4))
  · exact Residue.end59 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch242 g.peadcb.f1 (passf1_0 (a:=e) (b:=a) h6) (passf1_0 (a:=e) (b:=d) h9) (passf1_1 (a:=a) (b:=d) h3) (passf1_0 (a:=e) (b:=c) h8) (passf1_1 (a:=a) (b:=c) h1) (passf1_2 (a:=d) (b:=c) h5) (passf1_1 (a:=e) (b:=b) h7)
  · exact False.elim (wall43 g.padcbe.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=d) (b:=c) h5) (passf0_2 (a:=c) (b:=b) h2) (passf0_2 (a:=a) (b:=e) h6) (passf0_1 (a:=d) (b:=e) h9) (passf0_3 (a:=b) (b:=e) h7))
theorem branch253 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall1 g.pdaebc.r4 (passr4_0 (a:=a) (b:=e) h6) (passr4_2 (a:=a) (b:=b) h0) (passr4_1 (a:=e) (b:=c) h8) (passr4_3 (a:=b) (b:=c) h2))
  · exact branch251 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch252 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall6 g.pdcbea.f5 (passf5_0 (a:=d) (b:=c) h5) (passf5_0 (a:=c) (b:=e) h8) (passf5_2 (a:=d) (b:=a) h3) (passf5_2 (a:=c) (b:=a) h1) (passf5_4 (a:=e) (b:=a) h6))
theorem branch254 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall43 g.peadcb.f1 (passf1_0 (a:=e) (b:=a) h6) (passf1_1 (a:=a) (b:=d) h3) (passf1_2 (a:=d) (b:=c) h5) (passf1_2 (a:=e) (b:=b) h7) (passf1_1 (a:=a) (b:=b) h0) (passf1_3 (a:=c) (b:=b) h2))
  · exact branch253 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch77 g.pcdeab.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_5 (a:=d) (b:=b) h4) (passr5_2 (a:=e) (b:=b) h7)
  · exact False.elim (wall11 g.pedcab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=c) (b:=a) h1) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=c) (b:=b) h2) (passr1_5 (a:=a) (b:=b) h0))
theorem branch255 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch210 g.pcbdae.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pcdabe.r3 (passr3_1 (a:=c) (b:=b) h2) (passr3_1 (a:=d) (b:=b) h4) (passr3_4 (a:=c) (b:=e) h8)
  · exact branch210 g.pedbca.r4 (passr4_1 (a:=e) (b:=c) h8) (passr4_1 (a:=d) (b:=c) h5) (passr4_4 (a:=e) (b:=a) h6)
  · exact False.elim (wall11 g.padcbe.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=c) (b:=b) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_3 (a:=c) (b:=e) h8) (passf0_5 (a:=b) (b:=e) h7))
  · exact branch231 g.pbecad.r1 (passr1_0 (a:=b) (b:=e) h7) (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=e) (b:=c) h8)
  · exact branch210 g.pcabed.r4 (passr4_1 (a:=c) (b:=e) h8) (passr4_1 (a:=a) (b:=e) h6) (passr4_4 (a:=c) (b:=d) h5)
theorem branch256 (g : Table s a b c d e) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  exact branch231 g.paebcd.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_0 (a:=a) (b:=b) (follow (p:=a) (q:=e) (r:=b) 5 h6 h7 g.fifth)) (passr5_0 (a:=e) (b:=b) h7)
theorem branch257 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (cut2 g.paebcd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=e) (b:=d) h9))
  · exact Residue.end60 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall118 g.paebcd.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_1 (a:=e) (b:=b) h7) (passr5_1 (a:=e) (b:=c) h8) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=a) (b:=d) h3) (passr5_3 (a:=e) (b:=d) h9) (passr5_2 (a:=b) (b:=d) h4) (passr5_3 (a:=c) (b:=d) h5))
theorem branch258 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall119 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact Residue.end61 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall120 g.pabcde.r0 (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch259 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch257 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch258 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch260 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbeacd.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pceabd.r3 (passr3_5 (a:=c) (b:=d) h5) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall1 g.pabecd.r5 (passr5_0 (a:=b) (b:=e) h7) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9) (passr5_3 (a:=c) (b:=d) h5))
  · exact Residue.end62 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact Residue.end63 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9)
theorem branch261 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pacbde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.pcdaeb.r3 (passr3_0 (a:=c) (b:=e) h8) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=c) (b:=b) h2) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact branch260 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pdeabc.r0 (passr0_5 (a:=d) (b:=c) h5) (passr0_2 (a:=e) (b:=c) h8)
theorem branch262 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch210 g.pbcdae.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_4 (a:=b) (b:=e) h7)
  · exact branch255 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch256 g.pabcde.r0 (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch259 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch261 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch263 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch242 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch250 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch77 g.pbceda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_5 (a:=c) (b:=a) h1) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch254 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch262 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch264 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch210 g.pcbead.r2 (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=b) (b:=a) h0) (passr2_4 (a:=c) (b:=d) h5)
  · exact branch231 g.pbcdae.r1 (passr1_0 (a:=b) (b:=c) h2) (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=c) (b:=d) h5)
  · exact branch263 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_2 (a:=c) (b:=d) h5)
  · exact branch256 g.pacbed.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=c) (b:=d) h5)
  · exact branch256 g.pbcaed.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_2 (a:=c) (b:=d) h5)
  · exact branch263 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=d) (b:=c) h5)
theorem branch265 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact Residue.end64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peabcd.r5 (passr5_0 (a:=e) (b:=c) h8) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9) (passr5_3 (a:=b) (b:=d) h4) (passr5_5 (a:=c) (b:=d) h5))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pcdabe.r3 (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=d) (b:=e) h9)
theorem branch266 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact Residue.end65 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pbaced.r1 (passr1_0 (a:=b) (b:=e) h7) (passr1_2 (a:=c) (b:=e) h8) (passr1_1 (a:=b) (b:=d) h4) (passr1_3 (a:=c) (b:=d) h5) (passr1_5 (a:=e) (b:=d) h9))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall8 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=d) (b:=c) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9) (passr0_3 (a:=c) (b:=e) h8))
theorem branch267 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h8 : R 5 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall122 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall44 g.padceb.r1 (passr1_0 (a:=a) (b:=e) h6) (passr1_2 (a:=d) (b:=e) h9) (passr1_4 (a:=c) (b:=e) h8) (passr1_5 (a:=a) (b:=b) h0) (passr1_4 (a:=d) (b:=b) h4) (passr1_3 (a:=c) (b:=b) h2))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pabced.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_2 (a:=c) (b:=e) h8) (passf1_1 (a:=a) (b:=d) h3) (passf1_3 (a:=c) (b:=d) h5) (passf1_5 (a:=e) (b:=d) h9))
theorem branch268 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch265 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch266 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch267 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8)
theorem branch269 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact Residue.end66 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peabcd.r5 (passr5_0 (a:=e) (b:=c) h8) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9) (passr5_3 (a:=b) (b:=d) h4) (passr5_5 (a:=c) (b:=d) h5))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbdace.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=d) (b:=e) h9)
theorem branch270 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact Residue.end67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9)
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end68 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.pbdace.r3 (passr3_5 (a:=b) (b:=e) h7) (passr3_2 (a:=d) (b:=e) h9)
theorem branch271 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch269 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch270 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch267 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8)
theorem branch272 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 3 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pbcaed.f3 (passf3_0 (a:=b) (b:=e) h7) (passf3_2 (a:=a) (b:=e) h6) (passf3_1 (a:=b) (b:=d) h4) (passf3_3 (a:=a) (b:=d) h3) (passf3_5 (a:=e) (b:=d) h9))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (cut2 g.paebcd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=e) (b:=b) h7) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=e) (b:=c) h8) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=e) (b:=d) h9))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pacbde.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch273 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 3 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact False.elim (wall44 g.pacbde.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=c) (b:=d) h5) (passf0_4 (a:=b) (b:=d) h4) (passf0_5 (a:=a) (b:=e) h6) (passf0_4 (a:=c) (b:=e) h8) (passf0_3 (a:=b) (b:=e) h7))
  · exact branch272 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r2 (passr2_5 (a:=a) (b:=e) h6) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch267 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8)
theorem branch274 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch268 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch271 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch273 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch256 g.pdeacb.r0 (passr0_5 (a:=d) (b:=b) h4) (passr0_2 (a:=e) (b:=b) h7)
theorem branch275 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pecbad.f5 (passf5_0 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=e) (b:=d) h9) (passf5_3 (a:=b) (b:=d) h4) (passf5_5 (a:=a) (b:=d) h3))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.peabcd.r5 (passr5_0 (a:=e) (b:=c) h8) (passr5_2 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=d) h9) (passr5_3 (a:=b) (b:=d) h4) (passr5_5 (a:=c) (b:=d) h5))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch276 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch275 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall44 g.pcabde.r4 (passr4_0 (a:=c) (b:=d) h5) (passr4_2 (a:=a) (b:=d) h3) (passr4_4 (a:=b) (b:=d) h4) (passr4_5 (a:=c) (b:=e) h8) (passr4_4 (a:=a) (b:=e) h6) (passr4_3 (a:=b) (b:=e) h7))
  · exact branch256 g.pbcade.r2 (passr2_5 (a:=b) (b:=e) h7) (passr2_2 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
theorem branch277 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pecbad.f5 (passf5_0 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=e) (b:=d) h9) (passf5_3 (a:=b) (b:=d) h4) (passf5_5 (a:=a) (b:=d) h3))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact Residue.end69 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch278 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch256 g.paebcd.r1 (passr1_5 (a:=a) (b:=d) h3) (passr1_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall11 g.pecbad.f5 (passf5_0 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0) (passf5_1 (a:=e) (b:=d) h9) (passf5_3 (a:=b) (b:=d) h4) (passf5_5 (a:=a) (b:=d) h3))
  · exact branch256 g.pbeacd.r3 (passr3_5 (a:=b) (b:=d) h4) (passr3_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall123 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch256 g.pceabd.r5 (passr5_5 (a:=c) (b:=d) h5) (passr5_2 (a:=e) (b:=d) h9)
  · exact branch256 g.padbce.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=d) (b:=e) h9)
theorem branch279 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch275 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch277 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch278 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch256 g.pacbde.r3 (passr3_5 (a:=a) (b:=e) h6) (passr3_2 (a:=c) (b:=e) h8)
end Five
