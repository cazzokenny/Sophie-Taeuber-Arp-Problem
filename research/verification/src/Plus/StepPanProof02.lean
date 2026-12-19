import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I8
def B : Int := 22720000
def P : Co := [-225024, 1237616, -11848, 23]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[11610432, -54812, 23],[24896704, 292236, -1219],[13286272, 347048, -1242],[],[],[]⟩
def Q0 : Co := [53342080, -24840]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[29864000, 63900, -575],[29864000, 63900, -575],[13286272, 347048, -1242],[-11610432, 54812, -23],[-11610432, 54812, -23],[]⟩
def Q1 : Co := [53342080, -24840]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[35489664, 3976, 46],[45440000],[22720000],[-16577728, 283148, -667],[-29864000, -63900, 575],[-9950336, 3976, 46]⟩
def Q2 : Co := [40604160, -647680]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[16577728, -283148, 667],[39297728, -283148, 667],[22720000],[],[-13286272, -347048, 1242],[-13286272, -347048, 1242]⟩
def Q3 : Co := [-136008320, 720360]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[45440000],[45440000],[9950336, -3976, -46],[-19913664, -67876, 529],[-29864000, -63900, 575],[]⟩
def Q4 : Co := [-11280000, -23000]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [47257600, 227200]=true := by decide +kernel
def W0 : Co := [13286272, 347048, -1242]
def W2 : Co := [3335936, 351024, -1196]
def W3 : Co := [11610432, -54812, 23]
def W4 : Co := [4967296, -228336, 644]
def W5 : Co := [9433728, -347048, 1242]
def W7 : Co := [9950336, -3976, -46]
def W8 : Co := [15576000, -63900, 575]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,w2,w8⟩ (support c)+
    dot ⟨w5,0,0,0,0,w3+w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=47257600) (β:=227200) (by decide) affine (f2.hold z.2.2.1)
end I8

namespace I9
def B : Int := 262325100000
def P : Co := [-17839277, 89823204, -846078, -124, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[117531437319, -3842022741, 1795533, 11457],[236108910865, -4654537235, 2992555, 19095],[236108910865, -4654537235, 2992555, 19095],[],[],[]⟩
def Q0 : Co := [-223173676432170, 362198466420, 1020933270]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[291446450273, -1717882747, 598511, 3819],[410023923819, -2530397241, 1795533, 11457],[118577473546, -812514494, 1197022, 7638],[-117531437319, 3842022741, -1795533, -11457],[-117531437319, 3842022741, -1795533, -11457],[]⟩
def Q1 : Co := [24591332034160, -137980368160, -388926960]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[406072726454, 812514494, -1197022, -7638],[524650200000],[262325100000],[-190671615296, -775245956, 135928, 4812],[-309249088842, 37268538, -1061094, -2826],[-118577473546, 812514494, -1197022, -7638]⟩
def Q2 : Co := [14158665808760, 13540480240, -50563560]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[190671615296, 775245956, -135928, -4812],[452996715296, 775245956, -135928, -4812],[262325100000],[],[-236108910865, 4654537235, -2992555, -19095],[-118577473546, 812514494, -1197022, -7638]⟩
def Q3 : Co := [159832346555090, -99778210340, -192515790]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[524650200000],[524650200000],[118577473546, -812514494, 1197022, 7638],[-291446450273, 1717882747, -598511, -3819],[-291446450273, 1717882747, -598511, -3819],[]⟩
def Q4 : Co := [24591332034160, -137980368160, -388926960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [584984973000, 2623251000]=true := by decide +kernel
def W0 : Co := [118577473546, -812514494, 1197022, 7638]
def W2 : Co := [100774834977, -2493128703, 734439, 8631]
def W3 : Co := [117531437319, -3842022741, 1795533, 11457]
def W4 : Co := [73140177977, 4617268697, -1931461, -16269]
def W5 : Co := [143747626454, 812514494, -1197022, -7638]
def W7 : Co := [118577473546, -812514494, 1197022, 7638]
def W8 : Co := [114626276181, 2530397241, -1795533, -11457]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],(plus W2 W4),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2+w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w2+w8⟩ (support c)+
    dot ⟨w5,0,0,0,w3,w4⟩ (support d)+
    dot ⟨0,0,w8,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=584984973000) (β:=2623251000) (by decide) affine (f1.hold z.2.1)
end I9

namespace I10
def B : Int := 262325100000
def P : Co := [-17839277, 89823204, -846078, -124, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[117531437319, -3842022741, 1795533, 11457],[236108910865, -4654537235, 2992555, 19095],[236108910865, -4654537235, 2992555, 19095],[],[],[]⟩
def Q0 : Co := [-223173676432170, 362198466420, 1020933270]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[350735187046, -2124139994, 1197022, 7638],[350735187046, -2124139994, 1197022, 7638],[118577473546, -812514494, 1197022, 7638],[-117531437319, 3842022741, -1795533, -11457],[-117531437319, 3842022741, -1795533, -11457],[]⟩
def Q1 : Co := [24591332034160, -137980368160, -388926960]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[406072726454, 812514494, -1197022, -7638],[524650200000],[262325100000],[-190671615296, -775245956, 135928, 4812],[-309249088842, 37268538, -1061094, -2826],[-118577473546, 812514494, -1197022, -7638]⟩
def Q2 : Co := [14158665808760, 13540480240, -50563560]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[190671615296, 775245956, -135928, -4812],[452996715296, 775245956, -135928, -4812],[262325100000],[],[-236108910865, 4654537235, -2992555, -19095],[-118577473546, 812514494, -1197022, -7638]⟩
def Q3 : Co := [159832346555090, -99778210340, -192515790]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[524650200000],[524650200000],[118577473546, -812514494, 1197022, 7638],[-232157713500, 1311625500],[-350735187046, 2124139994, -1197022, -7638],[]⟩
def Q4 : Co := [24591332034160, -137980368160, -388926960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [584984973000, 2623251000]=true := by decide +kernel
def W0 : Co := [118577473546, -812514494, 1197022, 7638]
def W2 : Co := [41486098204, -2086871456, 135928, 4812]
def W3 : Co := [117531437319, -3842022741, 1795533, 11457]
def W4 : Co := [73140177977, 4617268697, -1931461, -16269]
def W5 : Co := [143747626454, 812514494, -1197022, -7638]
def W7 : Co := [118577473546, -812514494, 1197022, 7638]
def W8 : Co := [173915012954, 2124139994, -1197022, -7638]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,(plus W2 W4),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w7,w2+w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w2+w8⟩ (support c)+
    dot ⟨w5,0,0,0,w3,w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=584984973000) (β:=2623251000) (by decide) affine (f1.hold z.2.1)
end I10

namespace I11
def B : Int := 262325100000
def P : Co := [-17839277, 89823204, -846078, -124, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[117531437319, -3842022741, 1795533, 11457],[236108910865, -4654537235, 2992555, 19095],[236108910865, -4654537235, 2992555, 19095],[],[],[]⟩
def Q0 : Co := [-223173676432170, 362198466420, 1020933270]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[291446450273, -1717882747, 598511, 3819],[410023923819, -2530397241, 1795533, 11457],[118577473546, -812514494, 1197022, 7638],[-117531437319, 3842022741, -1795533, -11457],[-117531437319, 3842022741, -1795533, -11457],[]⟩
def Q1 : Co := [24591332034160, -137980368160, -388926960]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[406072726454, 812514494, -1197022, -7638],[524650200000],[262325100000],[-118797802069, -368988709, -462583, 993],[-381122902069, -368988709, -462583, 993],[-118577473546, 812514494, -1197022, -7638]⟩
def Q2 : Co := [14158665808760, 13540480240, -50563560]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[262545428523, 1181503203, -734439, -8631],[381122902069, 368988709, 462583, -993],[262325100000],[],[-236108910865, 4654537235, -2992555, -19095],[-118577473546, 812514494, -1197022, -7638]⟩
def Q3 : Co := [159832346555090, -99778210340, -192515790]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[524650200000],[524650200000],[118577473546, -812514494, 1197022, 7638],[-291446450273, 1717882747, -598511, -3819],[-291446450273, 1717882747, -598511, -3819],[]⟩
def Q4 : Co := [24591332034160, -137980368160, -388926960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [584984973000, 2623251000]=true := by decide +kernel
def W0 : Co := [118577473546, -812514494, 1197022, 7638]
def W2 : Co := [28901021750, -2899385950, 1332950, 12450]
def W3 : Co := [117531437319, -3842022741, 1795533, 11457]
def W4 : Co := [145013991204, 5023525944, -2529972, -20088]
def W5 : Co := [143747626454, 812514494, -1197022, -7638]
def W7 : Co := [118577473546, -812514494, 1197022, 7638]
def W8 : Co := [114626276181, 2530397241, -1795533, -11457]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],(plus W2 W4),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2+w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2+w8⟩ (support c)+
    dot ⟨0,w5,0,0,w3,w4⟩ (support d)+
    dot ⟨0,0,w8,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=584984973000) (β:=2623251000) (by decide) affine (f1.hold z.2.1)
end I11

end Pan04
