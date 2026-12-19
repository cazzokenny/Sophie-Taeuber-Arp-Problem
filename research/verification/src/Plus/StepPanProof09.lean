import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I36
def B : Int := 4393119900000000
def P : Co := [-155854401199, 236715105916, -1738560154, 415356, 81]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 17 := by decide +kernel
def H0 : Six Co := ⟨[2572493803663894, -48028521885722, 13308848562, 2461266],[3583556299798372, -51964363673636, 13617086556, 2532708],[3583556299798372, -51964363673636, 13617086556, 2532708],[],[],[]⟩
def Q0 : Co := [-15394297974490021000, 4452490046202000, 791297019000]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4372383481748283, 3707202731871, -462356991, -107163],[8765503381748283, 3707202731871, -462356991, -107163],[4393119900000000],[-2660618361563805, -5446484569785, 770594985, 178605],[-3671680857698283, -1510642781871, 462356991, 107163],[-1011062496134478, 3935841787914, -308237994, -71442]⟩
def Q1 : Co := [72226171324534320, -4412328409440, -1260236880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[7775177303865522, 3935841787914, -308237994, -71442],[8786239800000000],[4393119900000000],[-4372383481748283, -3707202731871, 462356991, 107163],[-5383445977882761, 228639056043, 154118997, 35721],[-1011062496134478, 3935841787914, -308237994, -71442]⟩
def Q2 : Co := [72226171324534320, -4412328409440, -1260236880]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2660618361563805, 5446484569785, -770594985, -178605],[7053738261563805, 5446484569785, -770594985, -178605],[4393119900000000],[],[-3583556299798372, 51964363673636, -13617086556, -2532708],[-1011062496134478, 3935841787914, -308237994, -71442]⟩
def Q3 : Co := [12877261382155999840, -4242003313649280, -744729694560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[8786239800000000],[8786239800000000],[1011062496134478, -3935841787914, 308237994, 71442],[-2572493803663894, 48028521885722, -13308848562, -2461266],[-2572493803663894, 48028521885722, -13308848562, -2461266],[]⟩
def Q4 : Co := [2372584249684952520, -201662075733840, -44046850680]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [10187645048100000, 4393119900000]=true := by decide +kernel
def W2 : Co := [3382057403865522, 3935841787914, -308237994, -71442]
def W3 : Co := [2572493803663894, -48028521885722, 13308848562, 2461266]
def W4 : Co := [3382057403865522, 3935841787914, -308237994, -71442]
def W6 : Co := [1011062496134478, -3935841787914, 308237994, 71442]
def W7 : Co := [1711765120184478, -1739281837914, 308237994, 71442]
def W8 : Co := [3402793822117239, 228639056043, 154118997, 35721]
def W9 : Co := [88124557899911, 53475006455507, -14079443547, -2639871]
def L0 : Six Co := ⟨W6,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],W3,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w6,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,0,w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,w2,0,w8⟩ (support c)+
    dot ⟨w4,0,0,0,w3,w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h2 h3 h4 h6 h7 h8 h9
      (val t W2) (val t W3) (val t W4) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=10187645048100000) (β:=4393119900000) (by decide) affine (f1.hold z.2.1)
end I36

namespace I37
def B : Int := 2520
def P : Co := [635, -1305, 21, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1115, -34, -1],[2925, -186, -3],[1810, -152, -2],[],[],[]⟩
def Q0 : Co := [3560, 40]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2230, -68, -2],[4040, -220, -4],[1810, -152, -2],[-1115, 34, 1],[-1115, 34, 1],[]⟩
def Q1 : Co := [3560, 40]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[4250, -178, -4],[4250, -178, -4],[1810, -152, -2],[-2230, 68, 2],[-2230, 68, 2],[]⟩
def Q2 : Co := [3560, 40]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2440, -26, -2],[4960, -26, -2],[2520],[],[-1810, 152, 2],[-1810, 152, 2]⟩
def Q3 : Co := [-5440, -80]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[5040],[5040],[2520],[-2440, 26, 2],[-4250, 178, 4],[]⟩
def Q4 : Co := [-5240, -40]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [6300, 252]=true := by decide +kernel
def W0 : Co := [1810, -152, -2]
def W2 : Co := [1810, -152, -2]
def W3 : Co := [1115, -34, -1]
def W4 : Co := [1115, -34, -1]
def W5 : Co := [210, 42]
def W8 : Co := [1810, -152, -2]
def W9 : Co := [710, 152, 2]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus (plus W3 W4) W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w4+w5⟩ (support d)+
    dot ⟨0,0,0,w9,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=6300) (β:=252) (by decide) affine (f3.hold z.2.2.2.1)
end I37

namespace I38
def B : Int := 5023693489080000000
def P : Co := [755289097216, -1282459821056, 28147101440, -50659520, -327760, 304, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1742497842174561280, 23016431286885120, -20826608972480, -224898538080, 374709220, 761190],[5217952836877444096, -33848082163275520, 236772511856320, 789918051200, -921627260, -2573836],[5023693489080000000],[],[],[]⟩
def Q0 : Co := [-423547354083659976284160, 11347816761923833290240, 30436023190289690240, -52654226112114560, -111223984206760]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[5631307052592719872, 76567155457365440, -149626169386880, -732306832720, 1022877460, 2428703],[5631307052592719872, 76567155457365440, -149626169386880, -732306832720, 1022877460, 2428703],[3475454994702882816, -56864513450160640, 257599120828800, 1014816589280, -1296336480, -3335026],[-1742497842174561280, -23016431286885120, 20826608972480, 224898538080, -374709220, -761190],[-1742497842174561280, -23016431286885120, 20826608972480, 224898538080, -374709220, -761190],[]⟩
def Q1 : Co := [-2522509548378571560568320, 22695633523847666580480, 60872046380579380480, -105308452224229120, -222447968413520]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[6044661268307995648, 186982393078006400, -536024850630080, -2254531716640, 2967382180, 7431242],[9520116263010878464, 130117879627845760, -278425729801280, -1239715127360, 1671045700, 4096216],[3475454994702882816, -56864513450160640, 257599120828800, 1014816589280, -1296336480, -3335026],[-2155852057889837056, -133431668907526080, 407225290215680, 1747123422000, -2319213940, -5763729],[-5631307052592719872, -76567155457365440, 149626169386880, 732306832720, -1022877460, -2428703],[]⟩
def Q2 : Co := [-2522509548378571560568320, 22695633523847666580480, 60872046380579380480, -105308452224229120, -222447968413520]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[6044661268307995648, 186982393078006400, -536024850630080, -2254531716640, 2967382180, 7431242],[10047386978160000000],[5023693489080000000],[-194259347797444096, 33848082163275520, -236772511856320, -789918051200, 921627260, 2573836],[-5217952836877444096, 33848082163275520, -236772511856320, -789918051200, 921627260, 2573836],[-3475454994702882816, 56864513450160640, -257599120828800, -1014816589280, 1296336480, 3335026]⟩
def Q3 : Co := [-6173536529548072523568640, -6089158561444482570240, -3117448281682785440, -9876563866583840, 3886344408160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[10047386978160000000],[10047386978160000000],[4002725709852004352, -186982393078006400, 536024850630080, 2254531716640, -2967382180, -7431242],[-6044661268307995648, -186982393078006400, 536024850630080, 2254531716640, -2967382180, -7431242],[-6044661268307995648, -186982393078006400, 536024850630080, 2254531716640, -2967382180, -7431242],[]⟩
def Q4 : Co := [11642102980388875620989440, -50649925248174683880960, -149062667669765665760, 273147694427156640, 552233576625640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [11253073415539200000, 50236934890800000]=true := by decide +kernel
def W0 : Co := [3475454994702882816, -56864513450160640, 257599120828800, 1014816589280, -1296336480, -3335026]
def W2 : Co := [3475454994702882816, -56864513450160640, 257599120828800, 1014816589280, -1296336480, -3335026]
def W3 : Co := [1548238494377117184, 56864513450160640, -257599120828800, -1014816589280, 1296336480, 3335026]
def W4 : Co := [413354215715275776, 110415237620640960, -386398681243200, -1522224883920, 1944504720, 5002539]
def W5 : Co := [3888809210418158592, 53550724170480320, -128799560414400, -507408294640, 648168240, 1667513]
def W8 : Co := [3475454994702882816, -56864513450160640, 257599120828800, 1014816589280, -1296336480, -3335026]
def W9 : Co := [527270715149121536, -130117879627845760, 278425729801280, 1239715127360, -1671045700, -4096216]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],(plus W8 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,0,w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,w3,w4+w5⟩ (support d)+
    dot ⟨0,0,0,w8+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=11253073415539200000) (β:=50236934890800000) (by decide) affine (f1.hold z.2.1)
end I38

namespace I39
def B : Int := 40000000
def P : Co := [6375144, -10816212, 46942, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[13914596, 44628, 1],[41340980, 235140, 5],[40000000],[],[],[]⟩
def Q0 : Co := [-7730240, -160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[45085192, 93256, 2],[45085192, 93256, 2],[27426384, 190512, 4],[-13914596, -44628, -1],[-13914596, -44628, -1],[]⟩
def Q1 : Co := [-3785120, -80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[66286808, -95256, -2],[80000000],[27426384, 190512, 4],[-17658808, 97256, 2],[-45085192, -93256, -2],[-13713192, -95256, -2]⟩
def Q2 : Co := [-3785120, -80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[52573616, -190512, -4],[80000000],[40000000],[-1340980, -235140, -5],[-41340980, -235140, -5],[-27426384, -190512, -4]⟩
def Q3 : Co := [19085600, 400]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[80000000],[80000000],[13713192, 95256, 2],[-31372000, 2000],[-45085192, -93256, -2],[]⟩
def Q4 : Co := [-3785120, -80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [97256000, 4000]=true := by decide +kernel
def W0 : Co := [27426384, 190512, 4]
def W2 : Co := [13713192, 95256, 2]
def W3 : Co := [12573616, -190512, -4]
def W4 : Co := [3744212, -141884, -3]
def W5 : Co := [34914808, -93256, -2]
def W7 : Co := [13713192, 95256, 2]
def W8 : Co := [34914808, -93256, -2]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,0,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w3,w4+w5⟩ (support d)+
    dot ⟨0,0,w8,0,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h7 h8
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=97256000) (β:=4000) (by decide) affine (f2.hold z.2.2.1)
end I39

end Pan04
