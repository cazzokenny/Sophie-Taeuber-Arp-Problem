import Plus.FiveCases
import Plus.FiveSym
import Plus.FiveFork
import Plus.FiveWall00
import Plus.FiveWall01
import Plus.FiveWall02
import Plus.FiveWall03
import Plus.FiveWall04
import Plus.FiveWall05
import Plus.FiveWall06
import Plus.FiveWall07
import Plus.FiveWall08
import Plus.FiveWall09
import Plus.FiveWall10
import Plus.FiveWall11
import Plus.FiveWall12
import Plus.FiveWall13
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch0 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h7 : R 0 b e) : Residue s := by
  exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) (follow (p:=a) (q:=b) (r:=e) 0 h0 h7 g.second)))
theorem branch1 (g : Table s a b c d e) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 4 d e) : Residue s := by
  exact False.elim (cut2 g.pdeabc.r4 (passr4_0 (a:=d) (b:=a) (follow (p:=d) (q:=e) (r:=a) 4 h9 h6 g.fifth)) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=d) (b:=b) (follow (p:=d) (q:=e) (r:=b) 4 h9 h7 g.fifth)) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=d) (b:=c) (follow (p:=d) (q:=e) (r:=c) 4 h9 h8 g.fifth)) (passr4_0 (a:=e) (b:=c) h8))
theorem branch2 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (cut1 g.peabcd.r4 (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=e) (b:=c) h8) (passr4_0 (a:=e) (b:=d) h9))
  · exact False.elim (tri2 g.pdeabc.r2 (passr2_0 (a:=d) (b:=e) h9) (passr2_1 (a:=d) (b:=a) h3) (passr2_2 (a:=e) (b:=a) h6) (passr2_1 (a:=d) (b:=b) h4) (passr2_2 (a:=e) (b:=b) h7) (passr2_1 (a:=d) (b:=c) h5) (passr2_2 (a:=e) (b:=c) h8))
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact branch1 g.pabcde.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch3 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall16 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9))
  · exact False.elim (tri3 g.peabcd.r4 (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_1 (a:=e) (b:=c) h8) (passr4_2 (a:=a) (b:=c) h1) (passr4_2 (a:=b) (b:=c) h2) (passr4_1 (a:=e) (b:=d) h9) (passr4_2 (a:=a) (b:=d) h3) (passr4_2 (a:=b) (b:=d) h4))
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact False.elim (wall3 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch4 (g : Table s a b c d e) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 4 c e) (h9 : R 4 d e) : Residue s := by
  exact False.elim (cut2 g.pabcde.r1 (passr1_0 (a:=a) (b:=c) (follow (p:=a) (q:=e) (r:=c) 1 h6 h8 g.fifth)) (passr1_0 (a:=b) (b:=c) (follow (p:=b) (q:=e) (r:=c) 1 h7 h8 g.fifth)) (passr1_0 (a:=a) (b:=d) (follow (p:=a) (q:=e) (r:=d) 1 h6 h9 g.fifth)) (passr1_0 (a:=b) (b:=d) (follow (p:=b) (q:=e) (r:=d) 1 h7 h9 g.fifth)) (passr1_0 (a:=a) (b:=e) h6) (passr1_0 (a:=b) (b:=e) h7))
theorem branch5 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pacdbe.f0 (passf0_0 (a:=c) (b:=d) h5) (passf0_2 (a:=c) (b:=e) h8) (passf0_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall13 g.pdbace.f3 (passf3_0 (a:=d) (b:=c) h5) (passf3_3 (a:=a) (b:=c) h1) (passf3_1 (a:=d) (b:=e) h9) (passf3_2 (a:=a) (b:=e) h6) (passf3_5 (a:=c) (b:=e) h8))
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact branch4 g.pabcde.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch6 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact branch2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch1 g.pabedc.r5 (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=d) (b:=c) h5)
  · exact branch5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch7 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pdcbae.f3 (passf3_0 (a:=d) (b:=c) h5) (passf3_0 (a:=c) (b:=b) h2) (passf3_2 (a:=d) (b:=e) h9) (passf3_2 (a:=c) (b:=e) h8) (passf3_1 (a:=b) (b:=e) h7))
  · exact False.elim (wall45 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact False.elim (wall3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pabdce.r0 (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch8 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pbcdae.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=c) (b:=d) h5) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch6 g.pdcbae.f3 (passf3_0 (a:=d) (b:=c) h5) (passf3_0 (a:=d) (b:=b) h4) (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=d) (b:=a) h3) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=d) (b:=e) h9) (passf3_1 (a:=c) (b:=e) h8)
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact False.elim (wall3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pabdce.r0 (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch9 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact branch7 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch8 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch1 g.pabedc.r5 (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=d) (b:=c) h5)
  · exact False.elim (wall3 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch10 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 4 b e) (h8 : R 4 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pabdce.f0 (passf0_0 (a:=b) (b:=d) h4) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall13 g.pdcabe.f3 (passf3_0 (a:=d) (b:=b) h4) (passf3_3 (a:=a) (b:=b) h0) (passf3_1 (a:=d) (b:=e) h9) (passf3_2 (a:=a) (b:=e) h6) (passf3_5 (a:=b) (b:=e) h7))
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact branch6 g.pdcbae.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=d) (b:=e) h9) (passr3_1 (a:=c) (b:=e) h8)
  · exact False.elim (wall4 g.pdbcae.r3 (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=d) (b:=e) h9) (passr3_1 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
theorem branch11 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall13 g.pcdabe.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_3 (a:=a) (b:=b) h0) (passf3_1 (a:=c) (b:=e) h8) (passf3_2 (a:=a) (b:=e) h6) (passf3_5 (a:=b) (b:=e) h7))
  · exact branch1 g.pabedc.r5 (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=d) (b:=c) h5)
  · exact branch10 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall4 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=c) (b:=e) h8) (passr3_1 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
theorem branch12 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall9 g.pecdab.f4 (passf4_0 (a:=e) (b:=c) h8) (passf4_0 (a:=e) (b:=a) h6) (passf4_2 (a:=e) (b:=b) h7) (passf4_1 (a:=c) (b:=b) h2) (passf4_4 (a:=a) (b:=b) h0))
  · exact False.elim (wall13 g.padcbe.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_3 (a:=c) (b:=b) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=b) (b:=e) h7))
  · exact branch1 g.pabedc.r5 (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=d) (b:=c) h5)
  · exact False.elim (wall3 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_2 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
  · exact False.elim (wall6 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=c) (b:=e) h8) (passr3_2 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
theorem branch13 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact branch6 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch9 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch4 g.paecdb.r5 (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=b) h7) (passr5_4 (a:=c) (b:=b) h2) (passr5_4 (a:=d) (b:=b) h4)
  · exact branch11 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch12 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch14 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 0 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall5 g.pcbade.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_2 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7) (passf3_1 (a:=a) (b:=e) h6))
  · exact False.elim (wall16 g.pdcbae.f3 (passf3_0 (a:=d) (b:=c) h5) (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=c) (b:=e) h8) (passf3_2 (a:=b) (b:=e) h7) (passf3_1 (a:=a) (b:=e) h6))
  · exact branch1 g.pabedc.r5 (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=d) (b:=c) h5)
  · exact False.elim (wall9 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch15 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=d) (b:=e) h9))
  · exact branch13 g.pdcbae.f3 (passf3_0 (a:=d) (b:=c) h5) (passf3_0 (a:=d) (b:=b) h4) (passf3_0 (a:=c) (b:=b) h2) (passf3_0 (a:=d) (b:=a) h3) (passf3_0 (a:=c) (b:=a) h1) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=d) (b:=e) h9)
  · exact branch0 g.pdcaeb.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=d) (b:=e) h9) (passr3_0 (a:=c) (b:=b) h2)
  · exact branch13 g.pdcbae.r3 (passr3_0 (a:=d) (b:=c) h5) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch16 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 0 c d) (h6 : R 2 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall9 g.peadcb.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=c) h8) (passr5_2 (a:=e) (b:=b) h7) (passr5_1 (a:=a) (b:=b) h0) (passr5_4 (a:=c) (b:=b) h2))
  · exact branch1 g.pabedc.r5 (passr5_1 (a:=a) (b:=c) h1) (passr5_1 (a:=b) (b:=c) h2) (passr5_1 (a:=e) (b:=c) h8) (passr5_4 (a:=d) (b:=c) h5)
  · exact False.elim (wall2 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_1 (a:=b) (b:=e) h7) (passr3_5 (a:=a) (b:=e) h6))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch17 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact branch14 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch15 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch4 g.paecdb.r5 (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=b) h7) (passr5_4 (a:=c) (b:=b) h2) (passr5_4 (a:=d) (b:=b) h4)
  · exact branch16 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch18 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact False.elim (cut1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=e) h6))
  · exact branch13 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch17 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_0 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch1 g.pbcdea.r2 (passr2_1 (a:=b) (b:=a) h0) (passr2_1 (a:=c) (b:=a) h1) (passr2_1 (a:=d) (b:=a) h3) (passr2_4 (a:=e) (b:=a) h6)
  · exact branch17 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=b) (b:=d) h4) (passf0_0 (a:=c) (b:=d) h5) (passf0_2 (a:=a) (b:=e) h6)
  · exact branch13 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=b) (b:=c) h2) (passf0_0 (a:=a) (b:=d) h3) (passf0_0 (a:=b) (b:=d) h4) (passf0_0 (a:=c) (b:=d) h5) (passf0_1 (a:=a) (b:=e) h6)
theorem branch19 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch0 g.pedabc.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=d) (b:=c) h5)
  · exact Residue.end1 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9)
  · exact Residue.end2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact branch1 g.pabcde.r0 (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch20 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch0 g.pedabc.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=d) (b:=c) h5)
  · exact False.elim (tri3 g.peabcd.r4 (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_1 (a:=e) (b:=c) h8) (passr4_2 (a:=a) (b:=c) h1) (passr4_2 (a:=b) (b:=c) h2) (passr4_1 (a:=e) (b:=d) h9) (passr4_2 (a:=a) (b:=d) h3) (passr4_2 (a:=b) (b:=d) h4))
  · exact Residue.end3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall51 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=d) h4) (passf0_0 (a:=b) (b:=c) h2) (passf0_5 (a:=a) (b:=e) h6) (passf0_5 (a:=b) (b:=e) h7) (passf0_2 (a:=d) (b:=e) h9) (passf0_4 (a:=c) (b:=e) h8))
  · exact False.elim (wall2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch21 (g : Table s a b c d e) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 4 d e) : Residue s := by
  exact False.elim (cut1 g.pdabce.r4 (passr4_0 (a:=d) (b:=a) (follow (p:=d) (q:=e) (r:=a) 4 h9 h6 g.fifth)) (passr4_0 (a:=d) (b:=b) (follow (p:=d) (q:=e) (r:=b) 4 h9 h7 g.fifth)) (passr4_0 (a:=d) (b:=c) h5) (passr4_0 (a:=d) (b:=e) h9))
theorem branch22 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact branch0 g.pedabc.r4 (passr4_0 (a:=e) (b:=d) h9) (passr4_0 (a:=e) (b:=a) h6) (passr4_0 (a:=e) (b:=b) h7) (passr4_0 (a:=d) (b:=c) h5)
  · exact False.elim (wall54 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (cut2 g.pcdabe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=d) (b:=e) h9))
  · exact branch21 g.pabcde.r0 (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall2 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch23 (g : Table s a b c d e) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 4 c e) : Residue s := by
  exact False.elim (cut2 g.pabcde.r1 (passr1_0 (a:=a) (b:=c) (follow (p:=a) (q:=e) (r:=c) 1 h6 h8 g.fifth)) (passr1_0 (a:=b) (b:=c) (follow (p:=b) (q:=e) (r:=c) 1 h7 h8 g.fifth)) (passr1_0 (a:=a) (b:=d) (follow (p:=a) (q:=c) (r:=d) 1 (follow (p:=a) (q:=e) (r:=c) 1 h6 h8 g.fifth) h5 g.third)) (passr1_0 (a:=b) (b:=d) (follow (p:=b) (q:=c) (r:=d) 1 (follow (p:=b) (q:=e) (r:=c) 1 h7 h8 g.fifth) h5 g.third)) (passr1_0 (a:=a) (b:=e) h6) (passr1_0 (a:=b) (b:=e) h7))
theorem branch24 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact branch19 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch20 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch22 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch23 g.pabcde.r0 (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch25 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 1 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdaeb.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=b) h2) (passr1_2 (a:=d) (b:=b) h4) (passr1_4 (a:=e) (b:=b) h7))
  · exact False.elim (wall86 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall46 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pabdce.r0 (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch26 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdaeb.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=b) h2) (passr1_2 (a:=d) (b:=b) h4) (passr1_4 (a:=e) (b:=b) h7))
  · exact False.elim (tri2 g.paebcd.f1 (passf1_0 (a:=a) (b:=e) h6) (passf1_1 (a:=a) (b:=b) h0) (passf1_2 (a:=e) (b:=b) h7) (passf1_1 (a:=a) (b:=c) h1) (passf1_2 (a:=e) (b:=c) h8) (passf1_1 (a:=a) (b:=d) h3) (passf1_2 (a:=e) (b:=d) h9))
  · exact Residue.end4 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pabdce.r0 (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch27 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdaeb.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=b) h2) (passr1_2 (a:=d) (b:=b) h4) (passr1_4 (a:=e) (b:=b) h7))
  · exact False.elim (wall87 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (cut2 g.pcdabe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=d) (b:=e) h9))
  · exact False.elim (wall3 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pabdce.r0 (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=d) (b:=e) h9))
theorem branch28 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact branch25 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8)
  · exact branch26 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch27 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pdcaeb.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=d) (b:=b) h4) (passf4_1 (a:=c) (b:=b) h2) (passf4_5 (a:=e) (b:=b) h7))
  · exact False.elim (wall0 g.pabcde.r0 (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=b) (b:=e) h7) (passr0_5 (a:=c) (b:=e) h8))
theorem branch29 (g : Table s a b c d e) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 4 b e) (h8 : R 4 c e) : Residue s := by
  exact False.elim (cut1 g.pabcde.r1 (passr1_0 (a:=a) (b:=b) (follow (p:=a) (q:=e) (r:=b) 1 h6 h7 g.fifth)) (passr1_0 (a:=a) (b:=c) (follow (p:=a) (q:=e) (r:=c) 1 h6 h8 g.fifth)) (passr1_0 (a:=a) (b:=d) (follow (p:=a) (q:=c) (r:=d) 1 (follow (p:=a) (q:=e) (r:=c) 1 h6 h8 g.fifth) h5 g.third)) (passr1_0 (a:=a) (b:=e) h6))
theorem branch30 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pabcde.f0 (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=b) (b:=e) h7) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall13 g.pcdabe.f3 (passf3_0 (a:=c) (b:=b) h2) (passf3_3 (a:=a) (b:=b) h0) (passf3_1 (a:=c) (b:=e) h8) (passf3_2 (a:=a) (b:=e) h6) (passf3_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall27 g.pdbaec.r3 (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=c) h5) (passr3_3 (a:=e) (b:=c) h8))
  · exact branch29 g.pabcde.r0 (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_4 (a:=c) (b:=e) h8)
  · exact False.elim (wall11 g.peadbc.r1 (passr1_0 (a:=e) (b:=b) h7) (passr1_2 (a:=d) (b:=b) h4) (passr1_1 (a:=e) (b:=c) h8) (passr1_3 (a:=d) (b:=c) h5) (passr1_5 (a:=b) (b:=c) h2))
theorem branch31 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h6 : R 1 a e) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall9 g.pecdab.f4 (passf4_0 (a:=e) (b:=c) h8) (passf4_0 (a:=e) (b:=a) h6) (passf4_2 (a:=e) (b:=b) h7) (passf4_1 (a:=c) (b:=b) h2) (passf4_4 (a:=a) (b:=b) h0))
  · exact False.elim (wall13 g.padcbe.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_3 (a:=c) (b:=b) h2) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=c) (b:=e) h8) (passr0_5 (a:=b) (b:=e) h7))
  · exact False.elim (wall12 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_5 (a:=a) (b:=e) h6) (passf0_1 (a:=b) (b:=e) h7) (passf0_3 (a:=c) (b:=e) h8))
  · exact False.elim (wall3 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=c) (b:=e) h8) (passr3_2 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
  · exact False.elim (wall6 g.pcbdae.r3 (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=b) (b:=a) h0) (passr3_2 (a:=c) (b:=e) h8) (passr3_2 (a:=b) (b:=e) h7) (passr3_4 (a:=a) (b:=e) h6))
theorem branch32 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact branch24 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch28 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch4 g.paecdb.r5 (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=b) h7) (passr5_4 (a:=c) (b:=b) h2) (passr5_4 (a:=d) (b:=b) h4)
  · exact branch30 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_1 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7)
  · exact branch31 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7)
theorem branch33 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 1 b e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdbea.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (wall23 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (wall17 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_3 (a:=d) (b:=e) h9))
  · exact False.elim (wall9 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch34 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdbea.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (cut1 g.peabcd.r5 (passr5_0 (a:=e) (b:=a) h6) (passr5_0 (a:=e) (b:=b) h7) (passr5_0 (a:=e) (b:=c) h8) (passr5_0 (a:=e) (b:=d) h9))
  · exact Residue.end5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8) (passr0_3 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch35 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall6 g.pcdbea.r1 (passr1_0 (a:=c) (b:=d) h5) (passr1_0 (a:=d) (b:=e) h9) (passr1_2 (a:=c) (b:=a) h1) (passr1_2 (a:=d) (b:=a) h3) (passr1_4 (a:=e) (b:=a) h6))
  · exact False.elim (wall88 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_2 (a:=d) (b:=e) h9))
  · exact False.elim (cut2 g.pcdabe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=d) (b:=e) h9))
  · exact False.elim (wall6 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=d) h4) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_4 (a:=d) (b:=e) h9))
  · exact False.elim (wall0 g.pbadce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=d) (b:=e) h9))
theorem branch36 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall5 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_1 (a:=c) (b:=e) h8))
  · exact branch34 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_2 (a:=c) (b:=e) h8)
  · exact branch35 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact False.elim (wall2 g.pdcbea.f4 (passf4_0 (a:=d) (b:=c) h5) (passf4_0 (a:=c) (b:=e) h8) (passf4_1 (a:=d) (b:=a) h3) (passf4_1 (a:=c) (b:=a) h1) (passf4_5 (a:=e) (b:=a) h6))
  · exact False.elim (wall0 g.pbacde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=c) (b:=e) h8))
theorem branch37 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch0 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=e) h7)
  · exact branch33 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch36 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_2 (a:=a) (b:=e) h6) (passr0_2 (a:=b) (b:=e) h7)
  · exact branch4 g.paecdb.r5 (passr5_1 (a:=a) (b:=b) h0) (passr5_1 (a:=e) (b:=b) h7) (passr5_4 (a:=c) (b:=b) h2) (passr5_4 (a:=d) (b:=b) h4)
  · exact False.elim (wall31 g.pdbaec.r3 (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=b) (b:=e) h7) (passr3_5 (a:=a) (b:=e) h6) (passr3_1 (a:=d) (b:=c) h5) (passr3_3 (a:=a) (b:=c) h1))
  · exact False.elim (wall0 g.pcabde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=e) h6) (passr0_5 (a:=b) (b:=e) h7))
theorem branch38 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 3 c e) : Residue s := by
  rcases g.test9 with h9|h9|h9|h9|h9|h9
  · exact branch0 g.padbce.r0 (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=d) (b:=e) h9)
  · exact False.elim (wall0 g.pbadce.f0 (passf0_0 (a:=a) (b:=d) h3) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=d) (b:=e) h9))
  · exact False.elim (wall1 g.pbaecd.r4 (passr4_0 (a:=a) (b:=e) h6) (passr4_2 (a:=a) (b:=c) h1) (passr4_1 (a:=e) (b:=d) h9) (passr4_3 (a:=c) (b:=d) h5))
  · exact False.elim (cut2 g.pcdabe.r3 (passr3_0 (a:=c) (b:=a) h1) (passr3_0 (a:=d) (b:=a) h3) (passr3_0 (a:=c) (b:=b) h2) (passr3_0 (a:=d) (b:=b) h4) (passr3_0 (a:=c) (b:=e) h8) (passr3_0 (a:=d) (b:=e) h9))
  · exact Residue.end6 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8) (passr0_4 (a:=d) (b:=e) h9)
  · exact False.elim (wall5 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=d) h4) (passf0_2 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_1 (a:=d) (b:=e) h9))
theorem branch39 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch0 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=c) (b:=e) h8)
  · exact False.elim (wall0 g.pbacde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_2 (a:=a) (b:=e) h6) (passf0_5 (a:=c) (b:=e) h8))
  · exact False.elim (wall6 g.pabdce.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=b) (b:=c) h2) (passf0_2 (a:=a) (b:=e) h6) (passf0_2 (a:=b) (b:=e) h7) (passf0_4 (a:=c) (b:=e) h8))
  · exact branch38 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3) (passr0_0 (a:=b) (b:=d) h4) (passr0_1 (a:=c) (b:=d) h5) (passr0_4 (a:=a) (b:=e) h6) (passr0_4 (a:=b) (b:=e) h7) (passr0_3 (a:=c) (b:=e) h8)
  · exact branch0 g.pecabd.r1 (passr1_0 (a:=e) (b:=c) h8) (passr1_0 (a:=e) (b:=a) h6) (passr1_0 (a:=e) (b:=b) h7) (passr1_0 (a:=c) (b:=d) h5)
  · exact False.elim (wall11 g.pebdac.r1 (passr1_0 (a:=e) (b:=a) h6) (passr1_2 (a:=d) (b:=a) h3) (passr1_1 (a:=e) (b:=c) h8) (passr1_3 (a:=d) (b:=c) h5) (passr1_5 (a:=a) (b:=c) h1))
end Five
