import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I179
def B : Int := 13740
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[6412, -229],[15292, -109],[8880, 120],[],[],[]⟩
def Q0 : Co := [-549600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[12824, -458],[21704, -338],[8880, 120],[-6412, 229],[-6412, 229],[]⟩
def Q1 : Co := [-549600]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[23358],[23358],[10534, 458],[-12824, 458],[-12824, 458],[]⟩
def Q2 : Co := [2097640]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[12824, -458],[23358],[13740],[],[-8880, -120],[-8880, -120]⟩
def Q3 : Co := [-998440]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[27480],[27480],[13740],[-9618],[-23358],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [31602, 1374]=true := by decide +kernel
def W0 : Co := [8880, 120]
def W2 : Co := [8880, 120]
def W3 : Co := [6412, -229]
def W4 : Co := [6412, -229]
def W5 : Co := [1654, 338]
def W8 : Co := [10534, 458]
def W9 : Co := [3206, -458]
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
  exact impossible crossP (by decide) avoidP g.pos (α:=31602) (β:=1374) (by decide) affine (f2.hold z.2.2.1)
end I179

namespace I180
def B : Int := 29931600000
def P : Co := [33120007, -38097141, -1359339, 473]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[8979480000],[38911080000],[29931600000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[32019120670, 31468060, -4730],[32165349865, -768230, 2365],[23185869865, -768230, 2365],[-8979480000],[-8979480000],[]⟩
def Q1 : Co := [6875386000, -946000]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[32019120670, 31468060, -4730],[45410855588, -1089092896, 376508],[29931600000],[-8979480000],[-32165349865, 768230, -2365],[-146229195, 32236290, -7095]⟩
def Q2 : Co := [9225811718680, -3071832280]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[46471465082, 1120560956, -381238],[59863200000],[29931600000],[-15479255588, 1089092896, -376508],[-45410855588, 1089092896, -376508],[-13391734918, 1120560956, -381238]⟩
def Q3 : Co := [-17953122337760, 6069308960]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[59863200000],[59863200000],[13391734918, -1120560956, 381238],[-32019120670, -31468060, 4730],[-32019120670, -31468060, 4730],[]⟩
def Q4 : Co := [8720435233080, -2996530680]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [69411380400, 29931600]=true := by decide +kernel
def W0 : Co := [23185869865, -768230, 2365]
def W1 : Co := [6745730135, 768230, -2365]
def W2 : Co := [23039640670, 31468060, -4730]
def W5 : Co := [16539865082, 1120560956, -381238]
def W7 : Co := [146229195, -32236290, 7095]
def W8 : Co := [13245505723, -1088324666, 374143]
def W9 : Co := [14452344412, 1089092896, -376508]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W2,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,W5,[],W1,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,(plus W7 W8),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨w7,w2,0,w0,0,0⟩ (support b)+
    dot ⟨w8,w5,0,w1,w2,0⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w9,w7+w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h1 h2 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=69411380400) (β:=29931600) (by decide) affine (f1.hold z.2.1)
end I180

namespace I181
def B : Int := 62036640
def P : Co := [-169209, 190368, -6034, -88, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[18610992],[80647632],[62036640],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[41329620, 11423500, -44756, -5628],[72390150, -2609918, 22378, 2814],[53779158, -2609918, 22378, 2814],[-18610992],[-18610992],[]⟩
def Q1 : Co := [22557045440, -9552592000, -211162560]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[66694689, 13953543, -55281, -8199],[97755219, -79875, 11853, 243],[62036640],[-18610992],[-72390150, 2609918, -22378, -2814],[-31060530, 14033418, -67134, -8442]⟩
def Q2 : Co := [47626928560, 4793362240, 118300560]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[93012750, 14033418, -67134, -8442],[124073280],[62036640],[-35718579, 79875, -11853, -243],[-97755219, 79875, -11853, -243],[-31060530, 14033418, -67134, -8442]⟩
def Q3 : Co := [40108062600, 1177007760, 13676040]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[124073280],[124073280],[31060530, -14033418, 67134, 8442],[-41329620, -11423500, 44756, 5628],[-41329620, -11423500, 44756, 5628],[]⟩
def Q4 : Co := [-110292036600, 3582222000, 79185960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [130276944, 6203664]=true := by decide +kernel
def W0 : Co := [53779158, -2609918, 22378, 2814]
def W1 : Co := [8257482, 2609918, -22378, -2814]
def W2 : Co := [22718628, 11423500, -44756, -5628]
def W5 : Co := [30976110, 14033418, -67134, -8442]
def W7 : Co := [31060530, -14033418, 67134, 8442]
def W8 : Co := [25365069, 2530043, -10525, -2571]
def W9 : Co := [26318061, 79875, -11853, -243]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W2,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W1,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W8 W9),W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨w7,w2,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w8+w9,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h1 h2 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=130276944) (β:=6203664) (by decide) affine (f1.hold z.2.1)
end I181

namespace I182
def B : Int := 59600000
def P : Co := [40179216, -42780576, 439576, -1256, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[17880000],[77480000],[59600000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[63670968, 398164, -2926, 3],[63670968, 398164, -2926, 3],[45790968, 398164, -2926, 3],[-17880000],[-17880000],[]⟩
def Q1 : Co := [-8582360, -62520, 90]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[73409032, -398164, 2926, -3],[83237936, 1392328, -5852, 6],[59600000],[-17880000],[-63670968, -398164, 2926, -3],[]⟩
def Q2 : Co := [-21456400, 625200, -900]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[73409032, -398164, 2926, -3],[119200000],[59600000],[-23637936, -1392328, 5852, -6],[-83237936, -1392328, 5852, -6],[-9828904, -1790492, 8778, -9]⟩
def Q3 : Co := [38621120, -500160, 720]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[119200000],[119200000],[45790968, 398164, -2926, 3],[-73409032, 398164, -2926, 3],[-73409032, 398164, -2926, 3],[]⟩
def Q4 : Co := [-8582360, -62520, 90]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [134696000, 596000]=true := by decide +kernel
def W0 : Co := [45790968, 398164, -2926, 3]
def W1 : Co := [13809032, -398164, 2926, -3]
def W2 : Co := [45790968, 398164, -2926, 3]
def W5 : Co := [49771096, -1790492, 8778, -9]
def W8 : Co := [9828904, 1790492, -8778, 9]
def W9 : Co := [35962064, -1392328, 5852, -6]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,W5,[],W1,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],W5,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],(plus W8 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h8 : R 0 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0,0,0⟩ (support b)+
    dot ⟨w8,w5,0,w1,w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,w5,0⟩ (support d)+
    dot ⟨0,0,0,w8+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h8 : R 0 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h1 h2 h5 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=134696000) (β:=596000) (by decide) affine (f2.hold z.2.2.1)
end I182

end Pan04
