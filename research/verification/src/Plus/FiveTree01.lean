import Plus.FiveTree00
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch40 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall9 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_1 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall25 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=d) h4) (passf0_2 (a:=d) (b:=c) h5) (passf0_2 (a:=a) (b:=e) h6) (passf0_1 (a:=b) (b:=e) h7) (passf0_3 (a:=c) (b:=e) h8))
  · exact False.elim (wall47 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall11 g.pebdac.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=c) h8) (passr1_3 (a:=d) (b:=c) h5) (passr1_5 (a:=a) (b:=c) h1))
theorem branch41 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall10 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7))
  · exact branch4 g.paecdb.r5 (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=b) h7) (passr5_4 (a:=c) (b:=b) h2) (passr5_4 (a:=d) (b:=b) h4)
  · exact branch39 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch40 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch42 (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 0 a d) (h6 : R 5 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  exact branch32 g.paebcd.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_0 (a:=a) (b:=b) (follow (p:=a) (q:=e) (r:=b) 5 h6 h7 g.fifth)) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=a) (b:=c) (follow (p:=a) (q:=e) (r:=c) 5 h6 h8 g.fifth)) (passr5_0 (a:=e) (b:=c) h8) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=a) (b:=d) h3)
theorem branch43 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall4 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact branch42 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall58 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8))
  · exact False.elim (wall2 g.pdcaeb.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=d) (b:=b) h4) (passf4_1 (a:=c) (b:=b) h2) (passf4_5 (a:=e) (b:=b) h7))
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch44 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pcdeba.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact False.elim (wall1 g.pabecd.r4 (passr4_0 (a:=b) (b:=e) h7) (passr4_2 (a:=b) (b:=c) h2) (passr4_1 (a:=e) (b:=d) h9) (passr4_3 (a:=c) (b:=d) h5))
  · exact False.elim (cut2 g.pcdabe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=d) (b:=e) h9))
  · exact Residue.end7 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall48 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch45 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 4 c e) : Residue s := by
  exact False.elim (tri2 g.paebcd.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_1 (a:=a) (b:=b) h0) (passr5_2 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=c) h1) (passr5_2 (a:=e) (b:=c) h8) (passr5_1 (a:=a) (b:=d) h3) (passr5_2 (a:=e) (b:=d) (follow (p:=e) (q:=c) (r:=d) 1 h8 h5 g.third)))
theorem branch46 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall3 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch44 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch45 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.peadbc.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_2 (a:=d) (b:=b) h4) (passr1_1 (a:=e) (b:=c) h8) (passr1_3 (a:=d) (b:=c) h5) (passr1_5 (a:=b) (b:=c) h2))
theorem branch47 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pcdeba.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact branch4 g.pabcde.r4 (passr4_1 (a:=a) (b:=e) h6) (passr4_1 (a:=b) (b:=e) h7) (passr4_4 (a:=c) (b:=e) h8) (passr4_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall50 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall51 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=b) (b:=d) h4) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9))
  · exact branch42 g.pcdabe.r3 (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_5 (a:=c) (b:=e) h8) (passr3_2 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6)
theorem branch48 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pcdeba.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact False.elim (wall2 g.paebdc.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_0 (a:=e) (b:=d) h9) (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=e) (b:=c) h8) (passr5_5 (a:=d) (b:=c) h5))
  · exact False.elim (cut2 g.pcdabe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=d) (b:=e) h9))
  · exact Residue.end8 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall52 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch49 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) : Residue s := by
  exact False.elim (tri3 g.peabcd.f2 (passf2_0 (a:=e) (b:=a) h6) (passf2_0 (a:=e) (b:=b) h7) (passf2_1 (a:=e) (b:=c) h8) (passf2_2 (a:=a) (b:=c) h1) (passf2_2 (a:=b) (b:=c) h2) (passf2_1 (a:=e) (b:=d) (follow (p:=e) (q:=c) (r:=d) 1 h8 h5 g.third)) (passf2_2 (a:=a) (b:=d) h3) (passf2_2 (a:=b) (b:=d) h4))
theorem branch50 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 5 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pcdeba.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pacdbe.f1 (passf1_0 (a:=c) (b:=d) h5) (passf1_2 (a:=c) (b:=e) h8) (passf1_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pdbaec.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=c) h5) (passr3_3 (a:=a) (b:=c) h1) (passr3_5 (a:=e) (b:=c) h8))
  · exact Residue.end9 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (cut1 g.peabcd.r2 (passr2_0 (a:=e) (b:=a) h6) (passr2_0 (a:=e) (b:=b) h7) (passr2_0 (a:=e) (b:=c) h8) (passr2_0 (a:=e) (b:=d) h9))
theorem branch51 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_1 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact branch47 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch48 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch49 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact branch50 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8)
theorem branch52 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_1 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7)
  · exact branch43 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch4 g.paecdb.r5 (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=b) h7) (passr5_4 (a:=c) (b:=b) h2) (passr5_4 (a:=d) (b:=b) h4)
  · exact branch46 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch51 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch53 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch32 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch37 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch1 g.pbcdea.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=d) (b:=a) h3) (passr2_4 (a:=e) (b:=a) h6)
  · exact branch41 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch52 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch54 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) : Residue s := by
  rcases g.test5 with h5|h5|h5|h5|h5|h5
  · exact branch18 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5)
  · exact branch53 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5)
  · exact branch53 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=b) (b:=d) h4) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=d) (b:=c) h5)
  · exact branch18 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=d) (b:=c) h5)
  · exact branch53 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=d) (b:=c) h5)
  · exact branch53 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=b) (b:=d) h4) (passf0_1 (a:=c) (b:=d) h5)
theorem branch55 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 0 c d) : Residue s := by
  exact branch54 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) (follow (p:=b) (q:=c) (r:=d) 0 h2 h5 g.third))
theorem branch56 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch21 g.pbcaed.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=d) h9)
  · exact Residue.end10 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact Residue.end11 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch0 g.pdebca.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=a) h6)
  · exact False.elim (wall64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch57 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch21 g.pbcaed.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=d) h9)
  · exact Residue.end12 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact Residue.end13 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch0 g.pdebca.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=a) h6)
  · exact False.elim (wall65 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch58 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch21 g.pbcaed.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=d) h9)
  · exact False.elim (wall55 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact Residue.end14 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch0 g.pdebca.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=a) h6)
  · exact False.elim (wall11 g.pdbace.r4 (passr4_0 (a:=d) (b:=c) h5) (passr4_2 (a:=a) (b:=c) h1) (passr4_1 (a:=d) (b:=e) h9) (passr4_3 (a:=a) (b:=e) h6) (passr4_5 (a:=c) (b:=e) h8))
theorem branch59 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact branch56 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch57 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch58 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch23 g.pabcde.r0 (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch60 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch21 g.pbcaed.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=d) h9)
  · exact False.elim (wall91 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall46 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact branch0 g.pdebca.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=a) h6)
  · exact False.elim (wall39 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch61 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch21 g.pbcaed.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=d) h9)
  · exact False.elim (tri2 g.paebcd.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_1 (a:=a) (b:=b) h0) (passf1_2 (a:=e) (b:=b) h7) (passf1_1 (a:=a) (b:=c) h1) (passf1_2 (a:=e) (b:=c) h8) (passf1_1 (a:=a) (b:=d) h3) (passf1_2 (a:=e) (b:=d) h9))
  · exact Residue.end15 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch0 g.pdebca.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=a) h6)
  · exact False.elim (wall39 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch62 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch21 g.pbcaed.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=e) (b:=d) h9)
  · exact False.elim (wall55 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_3 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact Residue.end16 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch0 g.pdebca.r4 (passr4_0 (a:=d) (b:=e) h9) (passr4_0 (a:=d) (b:=b) h4) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=e) (b:=a) h6)
  · exact False.elim (wall39 g.pdebca.f5 (passf5_0 (a:=d) (b:=e) h9) (passf5_0 (a:=e) (b:=b) h7) (passf5_1 (a:=d) (b:=c) h5) (passf5_5 (a:=b) (b:=c) h2) (passf5_1 (a:=e) (b:=a) h6) (passf5_2 (a:=b) (b:=a) h0))
theorem branch63 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact branch60 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch61 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch62 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall3 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch64 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h7 : R 3 b e) : Residue s := by
  exact branch54 g.pcbaed.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=c) (b:=e) (follow (p:=c) (q:=b) (r:=e) 3 h2 h7 g.second)) (passr3_0 (a:=b) (b:=e) h7)
theorem branch65 (g : Table s a b c d e) (h4 : R 1 b d) (h6 : R 1 a e) (h7 : R 4 b e) : Residue s := by
  exact branch64 g.pabdce.r1 (passr1_0 (a:=a) (b:=b) (follow (p:=a) (q:=e) (r:=b) 1 h6 h7 g.fifth)) (passr1_0 (a:=a) (b:=d) (follow (p:=a) (q:=b) (r:=d) 1 (follow (p:=a) (q:=e) (r:=b) 1 h6 h7 g.fifth) h4 g.second)) (passr1_0 (a:=b) (b:=d) h4) (passr1_3 (a:=b) (b:=e) h7)
theorem branch66 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact branch59 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch63 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch65 g.pabcde.r0 (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch67 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (cut1 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=e) (b:=c) h8) (passr5_0 (a:=e) (b:=d) h9))
  · exact Residue.end17 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall92 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch68 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pbdcea.r1 (passr1_0 (a:=b) (b:=d) h4) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=b) (b:=a) h0) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (wall92 g.pcbaed.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_0 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_1 (a:=a) (b:=e) h6) (passf3_2 (a:=c) (b:=d) h5) (passf3_2 (a:=b) (b:=d) h4) (passf3_4 (a:=e) (b:=d) h9))
  · exact Residue.end18 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall92 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch69 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch67 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch68 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pdcbea.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=c) (b:=a) h1) (passf4_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch70 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch64 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_3 (a:=b) (b:=e) h7)
  · exact branch33 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch69 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_3 (a:=b) (b:=e) h7)
  · exact False.elim (wall2 g.pdbcea.f4 (passf4_0 (a:=d) (b:=b) h4) (passf4_0 (a:=b) (b:=e) h7) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=b) (b:=a) h0) (passf4_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch71 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 3 c e) : Residue s := by
  exact Residue.end19 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) (follow (p:=d) (q:=b) (r:=e) 4 h4 h7 g.second))
theorem branch72 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall6 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch71 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch0 g.pebacd.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_0 (a:=e) (b:=a) h6) (passr1_0 (a:=e) (b:=c) h8) (passr1_0 (a:=b) (b:=d) h4)
  · exact False.elim (wall11 g.pebdac.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=c) h8) (passr1_3 (a:=d) (b:=c) h5) (passr1_5 (a:=a) (b:=c) h1))
theorem branch73 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 4 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch64 g.pcbade.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_3 (a:=b) (b:=e) h7)
  · exact False.elim (wall0 g.pcabde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall10 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7))
  · exact branch64 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_3 (a:=b) (b:=e) h7)
  · exact branch72 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall11 g.pecdab.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=b) h7) (passr1_3 (a:=d) (b:=b) h4) (passr1_5 (a:=a) (b:=b) h0))
theorem branch74 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall4 g.pcbdae.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7) (passf3_4 (a:=a) (b:=e) h6))
  · exact branch42 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact False.elim (wall58 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8))
  · exact False.elim (wall13 g.pcdabe.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_3 (a:=a) (b:=b) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_2 (a:=a) (b:=e) h6) (passr3_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch75 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) : Residue s := by
  exact Residue.end20 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) (follow (p:=d) (q:=b) (r:=e) 4 h4 h7 g.second))
theorem branch76 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch65 g.pacdeb.r5 (passr5_1 (a:=c) (b:=e) h8) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall3 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_1 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch75 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch45 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_5 (a:=a) (b:=e) h6) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall12 g.pebdac.f1 (passf1_0 (a:=e) (b:=b) h7) (passf1_0 (a:=b) (b:=d) h4) (passf1_5 (a:=e) (b:=c) h8) (passf1_1 (a:=b) (b:=c) h2) (passf1_3 (a:=d) (b:=c) h5))
theorem branch77 (g : Table s a b c d e) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 2 c e) : Residue s := by
  exact branch64 g.paecdb.r5 (passr5_0 (a:=a) (b:=e) h6) (passr5_0 (a:=a) (b:=c) (follow (p:=a) (q:=e) (r:=c) 5 h6 h8 g.fifth)) (passr5_0 (a:=e) (b:=c) h8) (passr5_3 (a:=e) (b:=b) h7)
theorem branch78 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch77 g.pbcead.r2 (passr2_5 (a:=b) (b:=d) h4) (passr2_5 (a:=c) (b:=d) h5) (passr2_2 (a:=e) (b:=d) h9)
  · exact False.elim (wall0 g.pabdce.f1 (passf1_0 (a:=b) (b:=d) h4) (passf1_2 (a:=b) (b:=e) h7) (passf1_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall11 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=e) h9) (passr3_2 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=b) h4) (passr3_3 (a:=a) (b:=b) h0) (passr3_5 (a:=e) (b:=b) h7))
  · exact Residue.end21 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall98 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_5 (a:=d) (b:=e) h9))
theorem branch79 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) : Residue s := by
  exact Residue.end22 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) (follow (p:=d) (q:=c) (r:=e) 4 h5 h8 g.third))
end Five
