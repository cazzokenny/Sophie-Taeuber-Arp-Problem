import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I192
def B : Int := 182747265707237760
def P : Co := [-63886509, 193434426, -25044521, -168796, 17253, 266, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[66088502388145800, 397698533656320, 97151823122320, -703475454720, -24584221560, -112307200],[122381879116908249, -834724503592734, 7172894166544, 169438418998, 1337332591, 1795932],[122381879116908249, -834724503592734, 7172894166544, 169438418998, 1337332591, 1795932],[],[],[]⟩
def Q0 : Co := [-5683242049981732188550800, 236574222690743613280320, 120521644427499736880, -41621472014420220480, -221277089127833600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[102140132984456040, 21596943893021280, 111865152894480, -17064893733120, -266230710360, -1017082080],[225435033217603800, -4827004566401520, 89795158236240, 7477233684480, 96239022840, 340080240],[159346530829458000, -5224703100057840, -7356664886080, 8180709139200, 120823244400, 452387440],[-66088502388145800, -397698533656320, -97151823122320, 703475454720, 24584221560, 112307200],[-66088502388145800, -397698533656320, -97151823122320, 703475454720, 24584221560, 112307200],[]⟩
def Q1 : Co := [425046590898310177993267200, -3834127672318843000627200, -526460918132564216012800, -7463648332653805158400, -27832997838286489600]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[161247587388739200],[284542487621886960, -26423948459422800, -22069994658240, 24542127417600, 362469733200, 1357162320],[123294900233147760, -26423948459422800, -22069994658240, 24542127417600, 362469733200, 1357162320],[-102140132984456040, -21596943893021280, -111865152894480, 17064893733120, 266230710360, 1017082080],[-102140132984456040, -21596943893021280, -111865152894480, 17064893733120, 266230710360, 1017082080],[]⟩
def Q2 : Co := [-741950743446598587797203200, 1864657340501691334176000, 826192230141987968544000, 12335467317232655174400, 46931746160989670400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[66088502388145800, 397698533656320, 97151823122320, -703475454720, -24584221560, -112307200],[225435033217603800, -4827004566401520, 89795158236240, 7477233684480, 96239022840, 340080240],[182747265707237760],[],[-122381879116908249, 834724503592734, -7172894166544, -169438418998, -1337332591, -1795932],[-56293376728762449, 1232423037249054, 89978928955776, -872913873718, -25921554151, -114103132]⟩
def Q3 : Co := [-3190359862952305350591600, -715840181730598988358720, -65928136410998026738480, -891334569567305424320, -3257847640657977600]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[161247587388739200],[343994853095976960],[182747265707237760],[-42687767510366040, 4827004566401520, -89795158236240, -7477233684480, -96239022840, -340080240],[-225435033217603800, 4827004566401520, -89795158236240, -7477233684480, -96239022840, -340080240],[-123294900233147760, 26423948459422800, 22069994658240, -24542127417600, -362469733200, -1357162320]⟩
def Q4 : Co := [325777754461222447343078400, 2448736290857007041529600, -233923697242853225529600, -3938862942997124371200, -15619623592917369600]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [354744692255226240, 10749839159249280]=true := by decide +kernel
def W0 : Co := [56293376728762449, -1232423037249054, -89978928955776, 872913873718, 25921554151, 114103132]
def W2 : Co := [123294900233147760, -26423948459422800, -22069994658240, 24542127417600, 362469733200, 1357162320]
def W3 : Co := [66088502388145800, 397698533656320, 97151823122320, -703475454720, -24584221560, -112307200]
def W4 : Co := [103053154100695551, -3992280062808786, 82622264069696, 7307795265482, 94901690249, 338284308]
def W7 : Co := [36051630596310240, 21199245359364960, 14713329772160, -16361418278400, -241646488800, -904774880]
def W8 : Co := [59107454404283160, -21596943893021280, -111865152894480, 17064893733120, 266230710360, 1017082080]
def W9 : Co := [23400734877779760, 5224703100057840, 7356664886080, -8180709139200, -120823244400, -452387440]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W9),W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w4,w9,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,0,0,w7+w9,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have z := smallFive f0.neg f1.neg f2.neg f3.neg f4.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,ev,vz,vp]
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=354744692255226240) (β:=10749839159249280) (by decide) affine (f1.hold z.2.1)
end I192

namespace I194
def B : Int := 1878352236
def P : Co := [194788, -253448, 3168, 172, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[528429444, -589968, -149220, -894],[1710420128, -4347864, 522924, 1652],[1181990684, -3757896, 672144, 2546],[],[],[]⟩
def Q0 : Co := [344540647776, -20036795952, -77388216]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1056858888, -1179936, -298440, -1788],[2238849572, -4937832, 373704, 758],[1181990684, -3757896, 672144, 2546],[-528429444, 589968, 149220, 894],[-528429444, 589968, 149220, 894],[]⟩
def Q1 : Co := [344540647776, -20036795952, -77388216]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1657369620],[2380688220, 49608810, 1008216, 3819],[1181990684, -3757896, 672144, 2546],[-1056858888, 1179936, 298440, 1788],[-1056858888, 1179936, 298440, 1788],[]⟩
def Q2 : Co := [-3144798531572, 30266150396, 127227439]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1198697536, 53366706, 336072, 1273],[2380688220, 49608810, 1008216, 3819],[1878352236],[],[-1181990684, 3757896, -672144, -2546],[-1181990684, 3757896, -672144, -2546]⟩
def Q3 : Co := [-5298883509592, -78459532064, -220391944]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1657369620],[3535721856],[1878352236],[-502335984, -49608810, -1008216, -3819],[-2380688220, -49608810, -1008216, -3819],[-723318600, -49608810, -1008216, -3819]⟩
def Q4 : Co := [7754600745612, 88266973572, 247940937]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [3093756624, 110491308]=true := by decide +kernel
def W0 : Co := [1181990684, -3757896, 672144, 2546]
def W2 : Co := [1181990684, -3757896, 672144, 2546]
def W3 : Co := [528429444, -589968, -149220, -894]
def W4 : Co := [528429444, -589968, -149220, -894]
def W5 : Co := [141838648, 54546642, 634512, 3061]
def W8 : Co := [458672084, -53366706, -336072, -1273]
def W9 : Co := [696361552, 3757896, -672144, -2546]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],[],(plus (plus W3 W4) W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W8 W9),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨0,w9,0,0,0,w3+w4+w5⟩ (support d)+
    dot ⟨0,0,0,0,w8+w9,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have z := smallFive f0.neg f1.neg f2.neg f3.neg f4.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,ev,vz,vp]
    exact pay h0 h2 h3 h4 h5 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=3093756624) (β:=110491308) (by decide) affine (f3.hold z.2.2.2.1)
end I194

namespace I195
def B : Int := 66773152908
def P : Co := [252769, -320984, 3618, 184, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[19074753775, -116451153, 9987411, 34321],[60523440659, -123714165, 187047, -21643],[41448686884, -7263012, -9800364, -55964],[],[],[]⟩
def Q0 : Co := [511436090136664, -18423835691968, -65305175096]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[38149507550, -232902306, 19974822, 68642],[79598194434, -240165318, 10174458, 12678],[41448686884, -7263012, -9800364, -55964],[-19074753775, 116451153, -9987411, -34321],[-19074753775, 116451153, -9987411, -34321],[]⟩
def Q1 : Co := [511436090136664, -18423835691968, -65305175096]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[58917487860],[84719088993, 1614562803, 29962233, 102963],[46569581443, 1847465109, 9987411, 34321],[-38149507550, 232902306, -19974822, -68642],[-38149507550, 232902306, -19974822, -68642],[]⟩
def Q2 : Co := [-4750850321457856, -63759051387248, -160198621576]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[38149507550, -232902306, 19974822, 68642],[84719088993, 1614562803, 29962233, 102963],[66773152908],[],[-41448686884, 7263012, 9800364, 55964],[-41448686884, 7263012, 9800364, 55964]⟩
def Q3 : Co := [-3335519506172161, 28877789960530, 110585522495]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[58917487860],[125690640768],[66773152908],[-17945936085, -1614562803, -29962233, -102963],[-84719088993, -1614562803, -29962233, -102963],[-25801601133, -1614562803, -29962233, -102963]⟩
def Q4 : Co := [7063497647356689, 71728932810654, 180223449273]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [113907143196, 3927832524]=true := by decide +kernel
def W0 : Co := [41448686884, -7263012, -9800364, -55964]
def W2 : Co := [41448686884, -7263012, -9800364, -55964]
def W3 : Co := [19074753775, -116451153, 9987411, 34321]
def W4 : Co := [19074753775, -116451153, 9987411, 34321]
def W5 : Co := [5120894559, 1854728121, 19787775, 90285]
def W8 : Co := [20767980310, 232902306, -19974822, -68642]
def W9 : Co := [20203571465, -1847465109, -9987411, -34321]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,W9,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W8 W9),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,0,w2+w5,0,0⟩ (support c)+
    dot ⟨w5,w9,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,0,0,w8+w9,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have z := smallFive f0.neg f1.neg f2.neg f3.neg f4.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,ev,vz,vp]
    exact pay h0 h2 h3 h4 h5 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=113907143196) (β:=3927832524) (by decide) affine (f2.hold z.2.2.1)
end I195

namespace I196
def B : Int := 102
def P : Co := [68, -225, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[36],[87],[51],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[56, 6],[131],[95],[-36],[-36],[]⟩
def Q1 : Co := [-68]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[90],[131],[75, -6],[-56, -6],[-56, -6],[]⟩
def Q2 : Co := [68]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[36],[138],[102],[],[-51],[-51]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[90],[192],[102],[-36],[-131],[-41]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [210, 6]=true := by decide +kernel
def W0 : Co := [51]
def W2 : Co := [75, -6]
def W3 : Co := [36]
def W4 : Co := [44]
def W7 : Co := [20, 6]
def W8 : Co := [34, -6]
def W9 : Co := [7]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),[],[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,(plus W7 W8),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,w8,0,w2,0,0⟩ (support c)+
    dot ⟨w4+w9,0,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,w9,w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have z := smallFive f0.neg f1.neg f2.neg f3.neg f4.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,ev,vz,vp]
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=210) (β:=6) (by decide) affine (f1.hold z.2.1)
end I196

namespace I197
def B : Int := 719505756
def P : Co := [158308, -173312, 3132, 160, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[126971604],[846477360],[719505756],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[577700700, -24514902, -558828, -2451],[577700700, -24514902, -558828, -2451],[450729096, -24514902, -558828, -2451],[-126971604],[-126971604],[]⟩
def Q1 : Co := [2195296562232, 30229241832, 102125817]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[634858020],[991775908, -2235312, -372552, -1634],[356917888, -2235312, -372552, -1634],[-220782812, 22279590, 186276, 817],[-577700700, 24514902, 558828, 2451],[]⟩
def Q2 : Co := [-1559483920216, -26870437184, -90778504]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[564312958, 2661696, 305472, 1567],[921230846, 426384, -67080, -67],[719505756],[-126971604],[-577700700, 24514902, 558828, 2451],[-356917888, 2235312, 372552, 1634]⟩
def Q3 : Co := [-626569901408, 6096604328, 30319687]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[634858020],[1354363776],[719505756],[-201725090, -426384, 67080, 67],[-921230846, -426384, 67080, 67],[-356917888, 2235312, 372552, 1634]⟩
def Q4 : Co := [-9242740608, -9455408976, -41667000]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [1185068304, 42323868]=true := by decide +kernel
def W0 : Co := [450729096, -24514902, -558828, -2451]
def W2 : Co := [356917888, -2235312, -372552, -1634]
def W3 : Co := [268776660, 24514902, 558828, 2451]
def W4 : Co := [93811208, -22279590, -186276, -817]
def W5 : Co := [343530146, 24941286, 491748, 2384]
def W8 : Co := [70545062, -2661696, -305472, -1567]
def W9 : Co := [362587868, 2235312, 372552, 1634]
def L0 : Six Co := ⟨(plus W0 W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],W3,W4,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w2,0⟩ (support c)+
    dot ⟨0,w9,0,w3,w4,w5⟩ (support d)+
    dot ⟨0,0,0,0,w9,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have z := smallFive f0.neg f1.neg f2.neg f3.neg f4.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,ev,vz,vp]
    exact pay h0 h2 h3 h4 h5 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=1185068304) (β:=42323868) (by decide) affine (f2.hold z.2.2.1)
end I197

end Quint05
