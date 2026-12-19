import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I32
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
def H2 : Six Co := ⟨[6254549697096960, -11341397112960, 143737032480, 81060360, -752655, -705],[6254549697096960, -11341397112960, 143737032480, 81060360, -752655, -705],[2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146],[-2928195154051584, 61902311957760, -418840221120, -438964800, 1949790, 1983],[-2928195154051584, 61902311957760, -418840221120, -438964800, 1949790, 1983],[]⟩
def Q2 : Co := [261715870605542400, 1296367009574400, -9815058288000, 4060697400, 16158600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5992946719715328, -78439035463680, 262732312320, 553688160, -888960, -1146],[8384918400000000],[4192459200000000],[-1127707634336256, -16536723505920, -156107908800, 114723360, 1060830, 837],[-5320166834336256, -16536723505920, -156107908800, 114723360, 1060830, 837],[-2391971680284672, -78439035463680, 262732312320, 553688160, -888960, -1146]⟩
def Q3 : Co := [-361834862487920640, 621593672094720, 9946743719040, -8654422320, -19184040]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[8384918400000000],[8384918400000000],[2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146],[-3862578016812288, 89780432576640, -406469344800, -634748520, 1641615, 1851],[-6254549697096960, 11341397112960, -143737032480, -81060360, 752655, 705],[]⟩
def Q4 : Co := [261715870605542400, 1296367009574400, -9815058288000, 4060697400, 16158600]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [9726505344000000, 41924592000000]=true := by decide +kernel
def W0 : Co := [4039492341428224, 40121209154560, -87577437440, -184562720, 296320, 382]
def W2 : Co := [2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146]
def W3 : Co := [152966858571776, -40121209154560, 87577437440, 184562720, -296320, -382]
def W4 : Co := [1647520661143552, -38317826309120, 175154874880, 369125440, -592640, -764]
def W5 : Co := [934382862760704, -27878120618880, -12370876320, 195783720, 308175, 132]
def W8 : Co := [2391971680284672, 78439035463680, -262732312320, -553688160, 888960, 1146]
def W9 : Co := [2130368702903040, 11341397112960, -143737032480, -81060360, 752655, 705]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W3 W4),(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,[],W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4,w5+w9⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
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
end I32

namespace I33
def B : Int := 2830953600000000
def P : Co := [-2699938857519, 14427163431594, -52353151185, -247760820, 336415, 1514, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[882336084373278, 41591304674430, -169873256100, -307243060, 1050310, 1142],[3231620983617642, 46081382712210, -63435154860, -326537100, 161730, 378],[2830953600000000],[],[],[]⟩
def Q0 : Co := [166221095864991840, -6207254482560, 949966072640, -4740344960, -5836960]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2383554669884550, 60920684598870, -382749458580, -268654980, 2827470, 2670],[3231620983617642, 46081382712210, -63435154860, -326537100, 161730, 378],[2349284899244364, 4490078037780, 106438101240, -19294040, -888580, -764],[-882336084373278, -41591304674430, 169873256100, 307243060, -1050310, -1142],[-882336084373278, -41591304674430, 169873256100, 307243060, -1050310, -1142],[]⟩
def Q1 : Co := [32059636679934720, -49658035860480, 7599728581120, -37922759680, -46695680]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[4813840886266908, 14839301886660, -319314303720, 57882120, 2665740, 2292],[5661907200000000],[2830953600000000],[-2607254134942275, -30460342299435, 191374729290, 134327490, -1413735, -1335],[-3455320448675367, -15621040412775, -127939574430, 192209610, 1252005, 957],[-848066313733092, 14839301886660, -319314303720, 57882120, 2665740, 2292]⟩
def Q2 : Co := [-38536684686520560, -1063237894702560, 6877707503040, -666416160, -8663760]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2607254134942275, 30460342299435, -191374729290, -134327490, 1413735, 1335],[5438207734942275, 30460342299435, -191374729290, -134327490, 1413735, 1335],[2830953600000000],[-400667383617642, -46081382712210, 63435154860, 326537100, -161730, -378],[-3231620983617642, -46081382712210, 63435154860, 326537100, -161730, -378],[-848066313733092, 14839301886660, -319314303720, 57882120, 2665740, 2292]⟩
def Q3 : Co := [-38536684686520560, -1063237894702560, 6877707503040, -666416160, -8663760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[5661907200000000],[5661907200000000],[848066313733092, -14839301886660, 319314303720, -57882120, -2665740, -2292],[-2383554669884550, -60920684598870, 382749458580, 268654980, -2827470, -2670],[-2383554669884550, -60920684598870, 382749458580, 268654980, -2827470, -2670],[]⟩
def Q4 : Co := [-121207363171885440, 2182341079748160, -22305109659840, 43995936960, 69860160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [6199788384000000, 28309536000000]=true := by decide +kernel
def W0 : Co := [2349284899244364, 4490078037780, 106438101240, -19294040, -888580, -764]
def W3 : Co := [481668700755636, -4490078037780, -106438101240, 19294040, 888580, 764]
def W4 : Co := [1501218585511272, 19329379924440, -212876202480, 38588080, 1777160, 1528]
def W5 : Co := [1982887286266908, 14839301886660, -319314303720, 57882120, 2665740, 2292]
def W7 : Co := [848066313733092, -14839301886660, 319314303720, -57882120, -2665740, -2292]
def W8 : Co := [2206586751324633, -15621040412775, -127939574430, 192209610, 1252005, 957]
def W9 : Co := [223699465057725, -30460342299435, 191374729290, 134327490, -1413735, -1335]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],(plus W3 W4),W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W8 W9),W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w8⟩ (support c)+
    dot ⟨w5,0,0,0,w3+w4,w9⟩ (support d)+
    dot ⟨0,0,w8+w9,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h3 h4 h5 h7 h8 h9
      (val t W0) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=6199788384000000) (β:=28309536000000) (by decide) affine (f1.hold z.2.1)
end I33

namespace I34
def B : Int := 140
def P : Co := [-6, 44, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[52, -4],[140],[140],[],[],[]⟩
def Q0 : Co := [-160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[118, -1],[206, 3],[88, 4],[-52, 4],[-52, 4],[]⟩
def Q1 : Co := [240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[228, 4],[228, 4],[88, 4],[-118, 1],[-118, 1],[]⟩
def Q2 : Co := [240]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[140],[280],[140],[],[-140],[-88, -4]⟩
def Q3 : Co := [-160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[280],[280],[140],[-140],[-228, -4],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [308, 14]=true := by decide +kernel
def W0 : Co := [88, 4]
def W2 : Co := [88, 4]
def W3 : Co := [52, -4]
def W4 : Co := [66, 3]
def W5 : Co := [22, 1]
def W8 : Co := [88, 4]
def W9 : Co := [52, -4]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨w9,0,0,0,w3,w4+w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=308) (β:=14) (by decide) affine (f1.hold z.2.1)
end I34

namespace I35
def B : Int := 524000
def P : Co := [78144, -92912, 392, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[182640, -20, 5],[540752, 3116, 7],[524000],[],[],[]⟩
def Q0 : Co := [-109760, -40]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[411408, -536, 3],[769520, 2600, 5],[358112, 3136, 2],[-182640, 20, -5],[-182640, 20, -5],[]⟩
def Q1 : Co := [-114720, -80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[819232, 516, 2],[819232, 516, 2],[358112, 3136, 2],[-411408, 536, -3],[-411408, 536, -3],[]⟩
def Q2 : Co := [-114720, -80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[689888, -3136, -2],[1048000],[524000],[-16752, -3116, -7],[-540752, -3116, -7],[-358112, -3136, -2]⟩
def Q3 : Co := [453920, 280]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1048000],[1048000],[358112, 3136, 2],[-461120, 2620],[-819232, -516, -2],[]⟩
def Q4 : Co := [-114720, -80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1173760, 5240]=true := by decide +kernel
def W0 : Co := [358112, 3136, 2]
def W2 : Co := [358112, 3136, 2]
def W3 : Co := [165888, -3136, -2]
def W4 : Co := [228768, -516, -2]
def W5 : Co := [49712, -2084, -3]
def W8 : Co := [358112, 3136, 2]
def W9 : Co := [228768, -516, -2]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus (plus W4 W5) W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,[],W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,0,w3,w4+w5+w9⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=1173760) (β:=5240) (by decide) affine (f1.hold z.2.1)
end I35

end Pan04
