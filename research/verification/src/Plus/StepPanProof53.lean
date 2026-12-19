import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I215
def B : Int := 40
def P : Co := [12, -32, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[32, 4],[32, 4],[16, 12],[],[],[]⟩
def Q0 : Co := [-160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[72, -6],[80],[16, 12],[-16, 8],[-32, -4],[-8, -6]⟩
def Q1 : Co := [-160]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[64, -12],[80],[40],[-26, 3],[-42, -9],[-16, -12]⟩
def Q2 : Co := [240]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[26, -3],[66, -3],[40],[],[-16, -12],[-16, -12]⟩
def Q3 : Co := [240]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[80],[80],[8, 6],[-24, 2],[-32, -4],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [112, 4]=true := by decide +kernel
def W0 : Co := [8, 6]
def W2 : Co := [38, -9]
def W3 : Co := [16, -8]
def W4 : Co := [10, 5]
def W5 : Co := [24, -12]
def W6 : Co := [8, 6]
def W7 : Co := [48, -4]
def L0 : Six Co := ⟨[],(plus W0 W6),W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W4),[],W0,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 5 b e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) :
    dot ⟨0,w0+w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w4,0,w0,w7⟩ (support b)+
    dot ⟨0,0,0,w5,0,w2⟩ (support c)+
    dot ⟨w5,0,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,w7,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h7 : R 5 b e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h7
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=112) (β:=4) (by decide) affine (f1.hold z.2.1)
end I215

namespace I216
def B : Int := 1068015503640000000000
def P : Co := [147216796875, -12553722656250, 203553328125, -150687500, -1680875, 550, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[696003540712242187500, 38691556215943312500, -47812450659125000, -337431135671000, 147376260700, 633616932],[957722955113507812500, 15624152656525687500, -10934221883875000, -127828863217000, 46300508900, 219148764],[551932679739773437500, -2103173384691937500, 25944006891375000, 81773409237000, -54775242900, -195319404],[],[],[]⟩
def Q0 : Co := [-21995473831639913846572500000, 131313822205348043810000000, 415519421092046392520000, -310315705834316464000, -985138479359415840]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1874311592878734375000, 23067403559417625000, -36878228775250000, -209602272454000, 101075751800, 414468168],[2136031007280000000000],[551932679739773437500, -2103173384691937500, 25944006891375000, 81773409237000, -54775242900, -195319404],[-405790275373734375000, -17727326041217625000, 36878228775250000, 209602272454000, -101075751800, -414468168],[-957722955113507812500, -15624152656525687500, 10934221883875000, 127828863217000, -46300508900, -219148764],[-261719414401265625000, 23067403559417625000, -36878228775250000, -209602272454000, 101075751800, 414468168]⟩
def Q1 : Co := [-32130492681099295042335000000, 16324956986350463260000000, 193872745859263079920000, -76590658596746144000, -320174538418184640]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1584098327540226562500, 2103173384691937500, -25944006891375000, -81773409237000, 54775242900, 195319404],[2136031007280000000000],[1068015503640000000000],[-404987045844943359375, 525793346172984375, -6486001722843750, -20443352309250, 13693810725, 48829851],[-1473002549484943359375, 525793346172984375, -6486001722843750, -20443352309250, 13693810725, 48829851],[-551932679739773437500, 2103173384691937500, -25944006891375000, -81773409237000, 54775242900, 195319404]⟩
def Q2 : Co := [-2654042194985100705866250000, -12058553707623870615000000, -17015316667381535580000, 24005382508164456000, 63582782631525360]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[921069869745169921875, 1577380038518953125, -19458005168531250, -61330056927750, 41081432175, 146489553],[1473002549484943359375, -525793346172984375, 6486001722843750, 20443352309250, -13693810725, -48829851],[1068015503640000000000],[],[-551932679739773437500, 2103173384691937500, -25944006891375000, -81773409237000, 54775242900, 195319404],[-551932679739773437500, 2103173384691937500, -25944006891375000, -81773409237000, 54775242900, 195319404]⟩
def Q3 : Co := [-2654042194985100705866250000, -12058553707623870615000000, -17015316667381535580000, 24005382508164456000, 63582782631525360]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2136031007280000000000],[2136031007280000000000],[261719414401265625000, -23067403559417625000, 36878228775250000, 209602272454000, -101075751800, -414468168],[-696003540712242187500, -38691556215943312500, 47812450659125000, 337431135671000, -147376260700, -633616932],[-696003540712242187500, -38691556215943312500, 47812450659125000, 337431135671000, -147376260700, -633616932],[]⟩
def Q4 : Co := [59434050902709410300640000000, -123521671776450765840000000, -575361533616546401280000, 338895599414733696000, 1178147452514549760]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [2937042635010000000000, 10680155036400000000]=true := by decide +kernel
def W0 : Co := [290213265338507812500, 20964230174725687500, -10934221883875000, -127828863217000, 46300508900, 219148764]
def W2 : Co := [663028457795056640625, 525793346172984375, -6486001722843750, -20443352309250, 13693810725, 48829851]
def W3 : Co := [405790275373734375000, 17727326041217625000, -36878228775250000, -209602272454000, 101075751800, 414468168]
def W4 : Co := [515279594371435546875, -16149946002698671875, 17420223606718750, 148272215526250, -59994319625, -267978615]
def W5 : Co := [516082823900226562500, 2103173384691937500, -25944006891375000, -81773409237000, 54775242900, 195319404]
def W6 : Co := [261719414401265625000, -23067403559417625000, 36878228775250000, 209602272454000, -101075751800, -414468168]
def W7 : Co := [1178308052166492187500, -15624152656525687500, 10934221883875000, 127828863217000, -46300508900, -219148764]
def L0 : Six Co := ⟨W6,W0,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W4),[],W0,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) :
    dot ⟨w6,w0,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w4,0,w0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,w7,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h7
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2937042635010000000000) (β:=10680155036400000000) (by decide) affine (f1.hold z.2.1)
end I216

namespace I217
def B : Int := 40
def P : Co := [12, -32, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[32, 4],[32, 4],[16, 12],[],[],[]⟩
def Q0 : Co := [-160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[72, -6],[80],[16, 12],[-16, 8],[-32, -4],[-8, -6]⟩
def Q1 : Co := [-160]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[64, -12],[80],[40],[-14, -3],[-54, -3],[-16, -12]⟩
def Q2 : Co := [240]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[38, -9],[54, 3],[40],[],[-16, -12],[-16, -12]⟩
def Q3 : Co := [240]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[80],[80],[8, 6],[-24, 2],[-32, -4],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [112, 4]=true := by decide +kernel
def W0 : Co := [8, 6]
def W2 : Co := [26, -3]
def W3 : Co := [16, -8]
def W4 : Co := [22, -1]
def W5 : Co := [24, -12]
def W6 : Co := [8, 6]
def W7 : Co := [48, -4]
def L0 : Six Co := ⟨[],(plus W0 W6),W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W4),[],W0,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) :
    dot ⟨0,w0+w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w4,0,w0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,w7,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h7
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=112) (β:=4) (by decide) affine (f1.hold z.2.1)
end I217

namespace I218
def B : Int := 280
def P : Co := [-88, 232, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[304, -3],[304, -3],[96, -12],[],[],[]⟩
def Q0 : Co := [-240]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[464, 12],[560],[280],[-248, -4],[-344, 8],[-96, 12]⟩
def Q1 : Co := [160]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[248, 4],[436, -2],[188, -6],[],[-96, 12],[-96, 12]⟩
def Q2 : Co := [160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[248, 4],[528, 4],[280],[],[-188, 6],[-188, 6]⟩
def Q3 : Co := [160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[560],[560],[96, -12],[-208, -9],[-304, 3],[]⟩
def Q4 : Co := [-240]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [616, 28]=true := by decide +kernel
def W1 : Co := [208, 9]
def W2 : Co := [92, 6]
def W4 : Co := [92, 6]
def W5 : Co := [248, 4]
def W6 : Co := [96, -12]
def W7 : Co := [216, 8]
def W8 : Co := [40, -5]
def L0 : Six Co := ⟨[],W6,W1,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],(plus W2 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],W5,[],[],(plus W1 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 2 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w6,w1,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2+w4,0,w7⟩ (support b)+
    dot ⟨w2,0,w5,0,0,w1+w8⟩ (support c)+
    dot ⟨w4,0,0,0,0,w5⟩ (support d)+
    dot ⟨0,0,w7+w8,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 2 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h1 h2 h4 h5 h6 h7 h8
      (val t W1) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=616) (β:=28) (by decide) affine (f1.hold z.2.1)
end I218

end Pan04
