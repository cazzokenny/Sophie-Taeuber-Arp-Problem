import Plus.FiveTree09
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem branch400 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 5 b d) (h5 : R 4 c d) (h7 : R 5 b e) : Residue s := by
  rcases g.test8 with h8|h8|h8|h8|h8|h8
  · exact branch256 g.paebdc.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=e) (b:=c) h8)
  · exact branch256 g.pbeadc.r2 (passr2_5 (a:=b) (b:=c) h2) (passr2_2 (a:=e) (b:=c) h8)
  · exact branch398 g.pcbdea.r4 (passr4_0 (a:=c) (b:=b) h2) (passr4_0 (a:=c) (b:=d) h5) (passr4_1 (a:=b) (b:=d) h4) (passr4_4 (a:=c) (b:=e) h8)
  · exact branch399 g.pcbdea.r4 (passr4_0 (a:=c) (b:=b) h2) (passr4_0 (a:=c) (b:=d) h5) (passr4_1 (a:=b) (b:=d) h4) (passr4_5 (a:=c) (b:=e) h8) (passr4_1 (a:=b) (b:=e) h7)
  · exact branch294 g.pcbdea.r4 (passr4_0 (a:=c) (b:=b) h2) (passr4_0 (a:=c) (b:=d) h5) (passr4_1 (a:=b) (b:=d) h4) (passr4_0 (a:=c) (b:=e) h8)
  · exact branch378 g.pcbdea.r4 (passr4_0 (a:=c) (b:=b) h2) (passr4_0 (a:=c) (b:=d) h5) (passr4_1 (a:=b) (b:=d) h4) (passr4_1 (a:=c) (b:=e) h8)
theorem branch401 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 5 b d) (h5 : R 4 c d) (h6 : R 5 a e) : Residue s := by
  rcases g.test7 with h7|h7|h7|h7|h7|h7
  · exact branch256 g.paecdb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=e) (b:=b) h7)
  · exact branch399 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_5 (a:=a) (b:=e) h6) (passr0_1 (a:=b) (b:=e) h7)
  · exact branch256 g.pdeacb.r3 (passr3_5 (a:=d) (b:=b) h4) (passr3_2 (a:=e) (b:=b) h7)
  · exact branch393 g.pbeacd.f3 (passf3_0 (a:=b) (b:=e) h7) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=e) (b:=a) h6) (passf3_2 (a:=b) (b:=c) h2)
  · exact branch256 g.pceadb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=e) (b:=b) h7)
  · exact branch400 g.pabcde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_5 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=b) (b:=e) h7)
theorem branch402 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h4 : R 5 b d) (h5 : R 4 c d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch294 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch378 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=e) h6)
  · exact branch393 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch398 g.pabced.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=e) h6)
  · exact branch401 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_5 (a:=b) (b:=d) h4) (passr0_4 (a:=c) (b:=d) h5) (passr0_5 (a:=a) (b:=e) h6)
theorem branch403 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 5 a d) : Residue s := by
  rcases g.test4 with h4|h4|h4|h4|h4|h4
  · exact branch256 g.padceb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=d) (b:=b) h4)
  · exact branch399 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_5 (a:=a) (b:=d) h3) (passr0_1 (a:=b) (b:=d) h4)
  · exact branch256 g.pabced.r0 (passr0_5 (a:=a) (b:=d) h3) (passr0_2 (a:=b) (b:=d) h4)
  · exact branch393 g.pbdace.f3 (passf3_0 (a:=b) (b:=d) h4) (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=d) (b:=a) h3) (passf3_2 (a:=b) (b:=c) h2)
  · exact branch256 g.pcdaeb.r5 (passr5_5 (a:=c) (b:=b) h2) (passr5_2 (a:=d) (b:=b) h4)
  · exact branch402 g.pdbace.r2 (passr2_0 (a:=d) (b:=b) h4) (passr2_0 (a:=d) (b:=a) h3) (passr2_1 (a:=b) (b:=a) h0) (passr2_5 (a:=b) (b:=c) h2) (passr2_4 (a:=a) (b:=c) h1)
theorem branch404 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) : Residue s := by
  rcases g.test3 with h3|h3|h3|h3|h3|h3
  · exact branch294 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_0 (a:=a) (b:=d) h3)
  · exact branch378 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_1 (a:=a) (b:=d) h3)
  · exact branch393 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_2 (a:=a) (b:=d) h3)
  · exact branch256 g.pbdcea.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=d) (b:=a) h3)
  · exact branch398 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_4 (a:=a) (b:=d) h3)
  · exact branch403 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2) (passr0_5 (a:=a) (b:=d) h3)
theorem branch405 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) : Residue s := by
  rcases g.test2 with h2|h2|h2|h2|h2|h2
  · exact branch231 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=b) (b:=c) h2)
  · exact branch404 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1) (passr0_1 (a:=b) (b:=c) h2)
  · exact branch404 g.pacbde.f0 (passf0_0 (a:=a) (b:=c) h1) (passf0_0 (a:=a) (b:=b) h0) (passf0_1 (a:=c) (b:=b) h2)
  · exact branch256 g.pabdec.r1 (passr1_5 (a:=a) (b:=c) h1) (passr1_2 (a:=b) (b:=c) h2)
  · exact branch404 g.pacbde.r0 (passr0_0 (a:=a) (b:=c) h1) (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=c) (b:=b) h2)
  · exact branch404 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_0 (a:=a) (b:=c) h1) (passf0_1 (a:=b) (b:=c) h2)
theorem branch406 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h3 : R 2 a d) : Residue s := by
  rcases g.test6 with h6|h6|h6|h6|h6|h6
  · exact branch405 g.pabecd.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=e) h6)
  · exact branch405 g.pacebd.r1 (passr1_0 (a:=a) (b:=c) h1) (passr1_0 (a:=a) (b:=e) h6)
  · exact branch405 g.padebc.r2 (passr2_0 (a:=a) (b:=d) h3) (passr2_0 (a:=a) (b:=e) h6)
  · exact branch256 g.pbecda.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pcebda.r5 (passr5_5 (a:=c) (b:=a) h1) (passr5_2 (a:=e) (b:=a) h6)
  · exact branch256 g.pdebca.r0 (passr0_5 (a:=d) (b:=a) h3) (passr0_2 (a:=e) (b:=a) h6)
theorem branch407 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) : Residue s := by
  rcases g.test3 with h3|h3|h3|h3|h3|h3
  · exact branch405 g.pabdce.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=d) h3)
  · exact branch405 g.pacdbe.r1 (passr1_0 (a:=a) (b:=c) h1) (passr1_0 (a:=a) (b:=d) h3)
  · exact branch406 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=c) h1) (passr0_2 (a:=a) (b:=d) h3)
  · exact branch256 g.pbdcea.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=d) (b:=a) h3)
  · exact branch256 g.pcdbea.r5 (passr5_5 (a:=c) (b:=a) h1) (passr5_2 (a:=d) (b:=a) h3)
  · exact branch406 g.pacbde.f1 (passf1_0 (a:=a) (b:=c) h1) (passf1_1 (a:=a) (b:=b) h0) (passf1_2 (a:=a) (b:=d) h3)
theorem branch408 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) : Residue s := by
  rcases g.test2 with h2|h2|h2|h2|h2|h2
  · exact branch256 g.pacdeb.r1 (passr1_5 (a:=a) (b:=b) h0) (passr1_2 (a:=c) (b:=b) h2)
  · exact branch407 g.pcabde.f5 (passf5_0 (a:=c) (b:=a) h1) (passf5_1 (a:=c) (b:=b) h2)
  · exact branch407 g.pbacde.f3 (passf3_0 (a:=b) (b:=a) h0) (passf3_1 (a:=b) (b:=c) h2)
  · exact branch405 g.pbacde.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_0 (a:=b) (b:=c) h2)
  · exact branch407 g.pbacde.r3 (passr3_0 (a:=b) (b:=a) h0) (passr3_1 (a:=b) (b:=c) h2)
  · exact branch256 g.pabdec.r3 (passr3_5 (a:=a) (b:=c) h1) (passr3_2 (a:=b) (b:=c) h2)
theorem branch409 (g : Table s a b c d e) (h0 : R 0 a b) : Residue s := by
  rcases g.test1 with h1|h1|h1|h1|h1|h1
  · exact branch405 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_0 (a:=a) (b:=c) h1)
  · exact branch407 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_1 (a:=a) (b:=c) h1)
  · exact branch408 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0) (passr0_2 (a:=a) (b:=c) h1)
  · exact branch256 g.pbcdea.r4 (passr4_5 (a:=b) (b:=a) h0) (passr4_2 (a:=c) (b:=a) h1)
  · exact branch408 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_2 (a:=a) (b:=c) h1)
  · exact branch407 g.pabcde.f0 (passf0_0 (a:=a) (b:=b) h0) (passf0_1 (a:=a) (b:=c) h1)
theorem branch410 (g : Table s a b c d e) : Residue s := by
  rcases g.test0 with h0|h0|h0|h0|h0|h0
  · exact branch409 g.pabcde.r0 (passr0_0 (a:=a) (b:=b) h0)
  · exact branch409 g.pabcde.r1 (passr1_0 (a:=a) (b:=b) h0)
  · exact branch409 g.pabcde.r2 (passr2_0 (a:=a) (b:=b) h0)
  · exact branch409 g.pabcde.r3 (passr3_0 (a:=a) (b:=b) h0)
  · exact branch409 g.pabcde.r4 (passr4_0 (a:=a) (b:=b) h0)
  · exact branch409 g.pabcde.r5 (passr5_0 (a:=a) (b:=b) h0)

/-- The covering theorem is a composition of ordinary proofs. No orbit-count,
optimization output, or finite search program is an assumption. -/
theorem fiveReduction (h : Attainable 5) : ∃ s, Residue s := by
  obtain ⟨s,a,b,c,d,e,g⟩ := starting h
  exact ⟨s,branch410 g⟩
#print axioms fiveReduction
end Five
