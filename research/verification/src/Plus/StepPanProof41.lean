import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I167
def B : Int := 280
def P : Co := [-88, 232, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[304, -3],[304, -3],[96, -12],[],[],[]⟩
def Q0 : Co := [-240]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[464, 12],[560],[188, -6],[-124, -2],[-312, 4],[-96, 12]⟩
def Q1 : Co := [160]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[372, 6],[560],[280],[-32, 4],[-312, 4],[-188, 6]⟩
def Q2 : Co := [160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[216, 8],[312, -4],[280],[],[-96, 12],[-96, 12]⟩
def Q3 : Co := [160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[560],[560],[96, -12],[-208, -9],[-304, 3],[]⟩
def Q4 : Co := [-240]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [616, 28]=true := by decide +kernel
def W2 : Co := [248, 4]
def W3 : Co := [208, 9]
def W4 : Co := [92, 6]
def W5 : Co := [92, 6]
def W6 : Co := [96, -12]
def W7 : Co := [248, 4]
def W9 : Co := [8, -1]
def L0 : Six Co := ⟨[],W6,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,[],W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],(plus W4 W5),[],[],[],(plus W3 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W9),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 5 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,0,w4,w7⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2⟩ (support c)+
    dot ⟨0,w4+w5,0,0,0,w3+w9⟩ (support d)+
    dot ⟨0,0,w7+w9,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 5 d e) : False := by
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
    exact pay h2 h3 h4 h5 h6 h7 h9
      (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=616) (β:=28) (by decide) affine (f3.hold z.2.2.2.1)
end I167

namespace I168
def B : Int := 101862032836800000000
def P : Co := [-2251829329773, 8897084768226, -142583768755, 90297180, 2932605, 5666, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[94041531143035474581, -1963407240398749635, 6116702526009090, 56459626388970, 95567372505, 47605833],[125323537918093576257, 5890221721196248905, -18350107578027270, -169378879166910, -286702117515, -142817499],[31282006775058101676, 7853628961594998540, -24466810104036360, -225838505555880, -382269490020, -190423332],[],[],[]⟩
def Q0 : Co := [1518359348819358656796364560, -15093348373677215857596480, -85125356204464682710560, -128501720557208665920, -60435075616637040]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[172442058898541898324, -7853628961594998540, 24466810104036360, 225838505555880, 382269490020, 190423332],[203724065673600000000],[101862032836800000000],[-83177095841713777020, -1679914124612787900, 7890107073401000, 56409334040200, 91725214100, 45111540],[-147509715608619554040, -2850518085041575800, 15780214146802000, 112818668080400, 183450428200, 90223080],[-31282006775058101676, -7853628961594998540, 24466810104036360, 225838505555880, 382269490020, 190423332]⟩
def Q1 : Co := [-1337754578997473723094261600, 32315188525423433792764800, 158589454077181605649600, 231721903966978595200, 107753693308778400]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[83177095841713777020, 1679914124612787900, -7890107073401000, -56409334040200, -91725214100, -45111540],[185039128678513777020, 1679914124612787900, -7890107073401000, -56409334040200, -91725214100, -45111540],[101862032836800000000],[],[-64332619766905777020, -1170603960428787900, 7890107073401000, 56409334040200, 91725214100, 45111540],[-64332619766905777020, -1170603960428787900, 7890107073401000, 56409334040200, 91725214100, 45111540]⟩
def Q2 : Co := [-78384872135497771774104000, -4872446457808203103008000, -20951066799970098256000, -29547988422235552000, -13567006941144000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[116227708833561452364, -5003110876553422740, 8686595957234360, 113019837475480, 198819061820, 100200252],[147509715608619554040, 2850518085041575800, -15780214146802000, -112818668080400, -183450428200, -90223080],[64332619766905777020, 1170603960428787900, -7890107073401000, -56409334040200, -91725214100, -45111540],[],[-31282006775058101676, -7853628961594998540, 24466810104036360, 225838505555880, 382269490020, 190423332],[-31282006775058101676, -7853628961594998540, 24466810104036360, 225838505555880, 382269490020, 190423332]⟩
def Q3 : Co := [-1620579246505745818724363520, 2743954679739201025436160, 32612325131717858027520, 54829525569674288640, 26683464865639680]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[203724065673600000000],[203724065673600000000],[31282006775058101676, 7853628961594998540, -24466810104036360, -225838505555880, -382269490020, -190423332],[-94041531143035474581, 1963407240398749635, -6116702526009090, -56459626388970, -95567372505, -47605833],[-94041531143035474581, 1963407240398749635, -6116702526009090, -56459626388970, -95567372505, -47605833],[]⟩
def Q4 : Co := [1518359348819358656796364560, -15093348373677215857596480, -85125356204464682710560, -128501720557208665920, -60435075616637040]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [241413017823216000000, 1018620328368000000]=true := by decide +kernel
def W2 : Co := [37529413069894222980, -1170603960428787900, 7890107073401000, 56409334040200, 91725214100, 45111540]
def W3 : Co := [94041531143035474581, -1963407240398749635, 6116702526009090, 56459626388970, 95567372505, 47605833]
def W4 : Co := [33050612991847675344, -6683025001166210640, 16576703030635360, 169429171515680, 290544275920, 145311792]
def W5 : Co := [83177095841713777020, 1679914124612787900, -7890107073401000, -56409334040200, -91725214100, -45111540]
def W6 : Co := [31282006775058101676, 7853628961594998540, -24466810104036360, -225838505555880, -382269490020, -190423332]
def W7 : Co := [56214350064980445960, -2850518085041575800, 15780214146802000, 112818668080400, 183450428200, 90223080]
def W9 : Co := [22186177690525977783, -3039703636154673105, 2569893431225270, 56560211086510, 103251689315, 52594419]
def L0 : Six Co := ⟨W6,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W2,W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],[],[],[],W5⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W4,W5,[],[],(plus W3 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W9),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 5 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h9 : R 5 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w6,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2,w4,w7⟩ (support b)+
    dot ⟨w2,0,0,0,0,w5⟩ (support c)+
    dot ⟨0,w4,w5,0,0,w3+w9⟩ (support d)+
    dot ⟨0,0,w7+w9,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 5 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h9 : R 5 d e) : False := by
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
    exact pay h2 h3 h4 h5 h6 h7 h9
      (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=241413017823216000000) (β:=1018620328368000000) (by decide) affine (f2.hold z.2.2.1)
end I168

namespace I169
def B : Int := 1957260000000
def P : Co := [-11361605632, 49080844032, -60120912, 2552, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[587178000000],[2544438000000],[1957260000000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1341090973056, -3619773792, 381948, 171],[2490900261760, -4728116320, 636580, 285],[1903722261760, -4728116320, 636580, 285],[-587178000000],[-587178000000],[]⟩
def Q1 : Co := [-3148344597120, 822514560, 227430]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2915257808704, -2086972528, 254632, 114],[2915257808704, -2086972528, 254632, 114],[1149809288704, -1108342528, 254632, 114],[-1341090973056, 3619773792, -381948, -171],[-1341090973056, 3619773792, -381948, -171],[]⟩
def Q2 : Co := [526444741760, -313338880, -86640]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2764710711296, 1108342528, -254632, -114],[3914520000000],[1957260000000],[-587178000000],[-2490900261760, 4728116320, -636580, -285],[-1149809288704, 1108342528, -254632, -114]⟩
def Q3 : Co := [2095455113600, -195836800, -54150]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[3914520000000],[3914520000000],[1149809288704, -1108342528, 254632, 114],[-1765448520000, 978630000],[-2915257808704, 2086972528, -254632, -114],[]⟩
def Q4 : Co := [526444741760, -313338880, -86640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [4298142960000, 1957260000]=true := by decide +kernel
def W0 : Co := [1903722261760, -4728116320, 636580, 285]
def W2 : Co := [1149809288704, -1108342528, 254632, 114]
def W3 : Co := [53537738240, 4728116320, -636580, -285]
def W4 : Co := [753912973056, -3619773792, 381948, 171]
def W5 : Co := [424357546944, 2641143792, -381948, -171]
def W8 : Co := [1149809288704, -1108342528, 254632, 114]
def W9 : Co := [999262191296, 2086972528, -254632, -114]
def L0 : Six Co := ⟨(plus W0 W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,W4,(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,[],W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w3,w4,w5+w9⟩ (support d)+
    dot ⟨0,0,w9,0,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=4298142960000) (β:=1957260000) (by decide) affine (f2.hold z.2.2.1)
end I169

namespace I170
def B : Int := 100
def P : Co := [28, -106, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[30],[130],[100],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[76, -1],[140, 5],[64, 6],[-30],[-30],[]⟩
def Q1 : Co := [-40]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[154, 1],[154, 1],[64, 6],[-76, 1],[-76, 1],[]⟩
def Q2 : Co := [-40]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[136, -6],[200],[100],[-30],[-94, -6],[-64, -6]⟩
def Q3 : Co := [120]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[200],[200],[64, 6],[-90, 5],[-154, -1],[]⟩
def Q4 : Co := [-40]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [220, 10]=true := by decide +kernel
def W0 : Co := [64, 6]
def W2 : Co := [64, 6]
def W3 : Co := [36, -6]
def W4 : Co := [46, -1]
def W5 : Co := [14, -4]
def W8 : Co := [64, 6]
def W9 : Co := [46, -1]
def L0 : Six Co := ⟨(plus W0 W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,[],(plus (plus W4 W5) W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,[],W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w3,0,w4+w5+w9⟩ (support d)+
    dot ⟨0,0,w9,0,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=220) (β:=10) (by decide) affine (f1.hold z.2.1)
end I170

end Pan04
