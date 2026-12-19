import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I171
def B : Int := 16890480000
def P : Co := [-16856576, 78954752, -4776640, -150400, 4640, 152, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[5067144000],[21957624000],[16890480000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[10361947328, -498559360, 75642800, -388000, -64345, -571],[24843301056, 1208905920, 45175680, -1670040, -64845, -477],[16890480000],[-5067144000],[-5067144000],[]⟩
def Q1 : Co := [-1119243468160, -131784875520, 633376160, 14370720, -88360]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[18558295872, -2224441920, 136577040, 2176080, -63345, -759],[24843301056, 1208905920, 45175680, -1670040, -64845, -477],[14481353728, 1707465280, -30467120, -1282040, -500, 94],[-10361947328, 498559360, -75642800, 388000, 64345, 571],[-10361947328, 498559360, -75642800, 388000, 64345, 571],[]⟩
def Q2 : Co := [572282974720, -1054279004160, 5067009280, 114965760, -706880]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[27495954816, -3433347840, 91401360, 3846120, 1500, -282],[33780960000],[16890480000],[-7952821056, -1208905920, -45175680, 1670040, 64845, 477],[-24843301056, -1208905920, -45175680, 1670040, 64845, 477],[-6285005184, -3433347840, 91401360, 3846120, 1500, -282]⟩
def Q3 : Co := [-10917546310080, 483497065440, 32960180880, 57506760, -2690280]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[33780960000],[33780960000],[6285005184, 3433347840, -91401360, -3846120, -1500, 282],[-18558295872, 2224441920, -136577040, -2176080, 63345, 759],[-18558295872, 2224441920, -136577040, -2176080, 63345, 759],[]⟩
def Q4 : Co := [11464506803520, 702566814240, -38660566320, -186843240, 3485520]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [37159056000, 1689048000]=true := by decide +kernel
def W0 : Co := [16890480000]
def W2 : Co := [14481353728, 1707465280, -30467120, -1282040, -500, 94]
def W4 : Co := [2409126272, -1707465280, 30467120, 1282040, 500, -94]
def W5 : Co := [8196348544, -1725882560, 60934240, 2564080, 1000, -188]
def W8 : Co := [6285005184, 3433347840, -91401360, -3846120, -1500, 282]
def W9 : Co := [8937658944, -1208905920, -45175680, 1670040, 64845, 477]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,W5,[],W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W4 W5),W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨w8,w5,0,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,0,w4+w5,w9⟩ (support d)+
    dot ⟨0,0,w9,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h2 h4 h5 h8 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=37159056000) (β:=1689048000) (by decide) affine (f2.hold z.2.2.1)
end I171

namespace I172
def B : Int := 1000
def P : Co := [-319, 582, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[300],[1300],[1000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[600],[1600],[1000],[-300],[-300],[]⟩
def Q1 : Co := []
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1373, 3],[1609, -1],[1000],[-600],[-836, 4],[-236, 4]⟩
def Q2 : Co := [80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1764, 4],[2000],[1000],[-609, 1],[-1609, 1],[-236, 4]⟩
def Q3 : Co := [80]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2000],[2000],[236, -4],[-600],[-600],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [2310, 10]=true := by decide +kernel
def W0 : Co := [1000]
def W2 : Co := [764, 4]
def W5 : Co := [764, 4]
def W7 : Co := [236, -4]
def W8 : Co := [773, 3]
def W9 : Co := [391, 1]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W7),[],[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W8 W9),W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2+w7,0,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w2,0,w8⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w8+w9,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h2 h5 h7 h8 h9
      (val t W0) (val t W2) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2310) (β:=10) (by decide) affine (f2.hold z.2.2.1)
end I172

namespace I173
def B : Int := 4517120000
def P : Co := [549624064, -737887232, 2676256, 11712, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1355136000],[5872256000],[4517120000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3004858112, 27647408, 96624, 99],[7369153792, -1593072, 8784, 9],[4517120000],[-1355136000],[-2205706752, 9558432, -52704, -54],[-850570752, 9558432, -52704, -54]⟩
def Q1 : Co := [-3063992320, -13585920, -20880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[6518583040, 7965360, -43920, -45],[7369153792, -1593072, 8784, 9],[4364295680, -29240480, -87840, -90],[-3004858112, -27647408, -96624, -99],[-3855428864, -18088976, -149328, -153],[-850570752, 9558432, -52704, -54]⟩
def Q2 : Co := [1885634560, 14991360, 23040]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[8183669248, 9558432, -52704, -54],[9034240000],[4517120000],[-2852033792, 1593072, -8784, -9],[-7369153792, 1593072, -8784, -9],[-850570752, 9558432, -52704, -54]⟩
def Q3 : Co := [-589178880, 702720, 1080]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[9034240000],[9034240000],[850570752, -9558432, 52704, 54],[-1355136000],[-1355136000],[]⟩
def Q4 : Co := [1767536640, -2108160, -3240]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [10479718400, 45171200]=true := by decide +kernel
def W0 : Co := [3666549248, 9558432, -52704, -54]
def W2 : Co := [3513724928, -19682048, -140544, -144]
def W4 : Co := [152824320, 29240480, 87840, 90]
def W5 : Co := [3513724928, -19682048, -140544, -144]
def W6 : Co := [850570752, -9558432, 52704, 54]
def W7 : Co := [1649722112, 27647408, 96624, 99]
def W8 : Co := [3513724928, -19682048, -140544, -144]
def W9 : Co := [1665086208, 1593072, -8784, -9]
def L0 : Six Co := ⟨(plus W0 W6),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W4 W5),W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w6,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,w7⟩ (support b)+
    dot ⟨0,w5,0,w2,0,w8⟩ (support c)+
    dot ⟨0,0,0,0,w4+w5,w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h2 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=10479718400) (β:=45171200) (by decide) affine (f1.hold z.2.1)
end I173

namespace I174
def B : Int := 4192459200000000
def P : Co := [-13543896805376, 14910082414592, -75426607360, -261264640, 437360, 1592, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[1280674492908032, -23584485648640, 243685346240, 69839360, -1357150, -1219],[5320166834336256, 16536723505920, 156107908800, -114723360, -1060830, -837],[4192459200000000],[],[],[]⟩
def Q0 : Co := [-124723169707018240, -357147521249280, 1075930317440, 59225280, -1459240]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2928195154051584, -61902311957760, 418840221120, 438964800, -1949790, -1983],[5320166834336256, 16536723505920, 156107908800, -114723360, -1060830, -837],[4039492341428224, 40121209154560, -87577437440, -184562720, 296320, 382],[-1280674492908032, 23584485648640, -243685346240, -69839360, 1357150, 1219],[-1280674492908032, 23584485648640, -243685346240, -69839360, 1357150, 1219],[]⟩
def Q1 : Co := [-36873709016145920, -2857180169994240, 8607442539520, 473802240, -11673920]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[5058563856954624, -50560914844800, 275103188640, 357904440, -1197135, -1278],[7450535537239296, 27878120618880, 12370876320, -195783720, -308175, -132],[2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146],[-2928195154051584, 61902311957760, -418840221120, -438964800, 1949790, 1983],[-2928195154051584, 61902311957760, -418840221120, -438964800, 1949790, 1983],[]⟩
def Q2 : Co := [261715870605542400, 1296367009574400, -9815058288000, 4060697400, 16158600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5992946719715328, -78439035463680, 262732312320, 553688160, -888960, -1146],[8384918400000000],[4192459200000000],[-1127707634336256, -16536723505920, -156107908800, 114723360, 1060830, 837],[-5320166834336256, -16536723505920, -156107908800, 114723360, 1060830, 837],[-2391971680284672, -78439035463680, 262732312320, 553688160, -888960, -1146]⟩
def Q3 : Co := [-361834862487920640, 621593672094720, 9946743719040, -8654422320, -19184040]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[8384918400000000],[8384918400000000],[2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146],[-5058563856954624, 50560914844800, -275103188640, -357904440, 1197135, 1278],[-5058563856954624, 50560914844800, -275103188640, -357904440, 1197135, 1278],[]⟩
def Q4 : Co := [261715870605542400, 1296367009574400, -9815058288000, 4060697400, 16158600]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [9726505344000000, 41924592000000]=true := by decide +kernel
def W0 : Co := [4039492341428224, 40121209154560, -87577437440, -184562720, 296320, 382]
def W2 : Co := [2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146]
def W3 : Co := [152966858571776, -40121209154560, 87577437440, 184562720, -296320, -382]
def W4 : Co := [1647520661143552, -38317826309120, 175154874880, 369125440, -592640, -764]
def W5 : Co := [2130368702903040, 11341397112960, -143737032480, -81060360, 752655, 705]
def W8 : Co := [2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146]
def W9 : Co := [934382862760704, -27878120618880, -12370876320, 195783720, 308175, 132]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W3 W4),(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4,w5+w9⟩ (support d)+
    dot ⟨0,0,w9,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=9726505344000000) (β:=41924592000000) (by decide) affine (f1.hold z.2.1)
end I174

end Pan04
