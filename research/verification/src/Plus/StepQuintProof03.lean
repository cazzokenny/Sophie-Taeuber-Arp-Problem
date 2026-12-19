import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I24
def B : Int := 16796000
def P : Co := [38787, -39549, 537, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[4552020, -262200, -380],[14089830, -343900, -570],[14089830, -343900, -570],[],[],[]⟩
def Q0 : Co := [3500544800, 4909600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[9686010, -131100, -190],[19223820, -212800, -380],[9537810, -81700, -190],[-4552020, 262200, 380],[-4552020, 262200, 380],[]⟩
def Q1 : Co := [-715574200, -1227400]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[14820000],[24357810, -81700, -190],[9537810, -81700, -190],[-9686010, 131100, 190],[-9686010, 131100, 190],[]⟩
def Q2 : Co := [-715574200, -1227400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[11624059, 83210, 179],[21161869, 1510, -11],[16796000],[],[-14089830, 343900, 570],[-9537810, 81700, 190]⟩
def Q3 : Co := [-1853813280, -1912160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[14820000],[31616000],[16796000],[-4365869, -1510, 11],[-21161869, -1510, 11],[-9537810, 81700, 190]⟩
def Q4 : Co := [-215583120, -542640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [29343600, 98800]=true := by decide +kernel
def W0 : Co := [9537810, -81700, -190]
def W2 : Co := [9537810, -81700, -190]
def W3 : Co := [4552020, -262200, -380]
def W4 : Co := [5133990, 131100, 190]
def W5 : Co := [1938049, 214310, 369]
def W8 : Co := [3195941, -83210, -179]
def W9 : Co := [7258190, 81700, 190]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w2,0,0⟩ (support c)+
    dot ⟨0,w9,0,0,w3,w4+w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=29343600) (β:=98800) (by decide) affine (f1.hold z.2.1)
end I24

namespace I25
def B : Int := 8398000
def P : Co := [38787, -39549, 537, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[2276010, -131100, -190],[7044915, -171950, -285],[7044915, -171950, -285],[],[],[]⟩
def Q0 : Co := [875136200, 1227400]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4843005, -65550, -95],[9611910, -106400, -190],[4768905, -40850, -95],[-2276010, 131100, 190],[-2276010, 131100, 190],[]⟩
def Q1 : Co := [-178893550, -306850]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[7410000],[12178905, -40850, -95],[4768905, -40850, -95],[-4843005, 65550, 95],[-4843005, 65550, 95],[]⟩
def Q2 : Co := [-178893550, -306850]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[3997482, 21180, 42],[12395482, 21180, 42],[8398000],[],[-7044915, 171950, 285],[-4768905, 40850, 95]⟩
def Q3 : Co := [-463453320, -478040]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[7410000],[15808000],[8398000],[-3997482, -21180, -42],[-8766387, 19670, 53],[-4768905, 40850, 95]⟩
def Q4 : Co := [-53895780, -135660]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [14671800, 49400]=true := by decide +kernel
def W0 : Co := [4768905, -40850, -95]
def W2 : Co := [4768905, -40850, -95]
def W3 : Co := [2276010, -131100, -190]
def W4 : Co := [1721472, 152280, 232]
def W7 : Co := [845523, -86730, -137]
def W8 : Co := [2566995, 65550, 95]
def W9 : Co := [3629095, 40850, 95]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],(plus W4 W7),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],(plus W7 W8)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4+w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w9,0,0,0,w3,w4⟩ (support d)+
    dot ⟨0,0,0,w9,0,w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=14671800) (β:=49400) (by decide) affine (f1.hold z.2.1)
end I25

namespace I26
def B : Int := 20060000
def P : Co := [137443, -167449, 293, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[5292139, -1400, -11],[18712689, -400, 39],[13420550, 1000, 50],[],[],[]⟩
def Q0 : Co := [2725100, -18700]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[10584278, -2800, -22],[24004828, -1800, 28],[13420550, 1000, 50],[-5292139, 1400, 11],[-5292139, 1400, 11],[]⟩
def Q1 : Co := [2725100, -18700]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[17700000],[24068100, 61000, 100],[13420550, 1000, 50],[-10584278, 2800, 22],[-10584278, 2800, 22],[]⟩
def Q2 : Co := [-94997700, -5100]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10647550, 60000, 50],[30707550, 60000, 50],[20060000],[],[-13420550, -1000, -50],[-13420550, -1000, -50]⟩
def Q3 : Co := [-78795000, -85000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[17700000],[37760000],[20060000],[-10647550, -60000, -50],[-24068100, -61000, -100],[-6368100, -61000, -100]⟩
def Q4 : Co := [168342500, 127500]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [34574000, 118000]=true := by decide +kernel
def W0 : Co := [13420550, 1000, 50]
def W2 : Co := [13420550, 1000, 50]
def W3 : Co := [5292139, -1400, -11]
def W4 : Co := [5292139, -1400, -11]
def W5 : Co := [63272, 62800, 72]
def W8 : Co := [7052450, -60000, -50]
def W9 : Co := [6639450, -1000, -50]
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
  exact impossible crossP (by decide) avoidP g.pos (α:=34574000) (β:=118000) (by decide) affine (f3.hold z.2.2.2.1)
end I26

namespace I27
def B : Int := 651234832245792000000000
def P : Co := [-9111047346289711, 16310993011106058, 391139297565615, -99268908660, -33652065, 4938, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[180210323144760862626648, 2306980761815255646960, -2599607426712168240, 677599790895360, 53254546200, -25633584],[599240716460146410807741, -9732548580936583630605, 10552553723783332770, -2395113077718330, -259933774575, 86501847],[419030393315385548181093, -12039529342751839277565, 13152161150495501010, -3072712868613690, -313188320775, 112135431],[],[],[]⟩
def Q0 : Co := [-2504832507613760164078530281616, 4837716603816583416165975312, -3328013739431818129219344, 958589564597304357168, -97730721657099936]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[366195154533823213959241, 316232536320475472495, 228717749741608570, -12293442592930, -19422465875, -2165053],[725303341775559867918482, 824004729183830944990, 457435499483217140, -24586885185860, -38844931750, -4330106],[419030393315385548181093, -12039529342751839277565, 13152161150495501010, -3072712868613690, -313188320775, 112135431],[-180210323144760862626648, -2306980761815255646960, 2599607426712168240, -677599790895360, -53254546200, 25633584],[-180210323144760862626648, -2306980761815255646960, 2599607426712168240, -677599790895360, -53254546200, 25633584],[]⟩
def Q1 : Co := [-4834774125556777077163969378918, 7765980398521078070069147576, -4613788226621396772999012, 1269533950611837732664, -132621980411639078]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[574618969628640000000000],[933727156870376653959241, 507772192863355472495, 228717749741608570, -12293442592930, -19422465875, -2165053],[359108187241736653959241, 507772192863355472495, 228717749741608570, -12293442592930, -19422465875, -2165053],[-366195154533823213959241, -316232536320475472495, -228717749741608570, 12293442592930, 19422465875, 2165053],[-366195154533823213959241, -316232536320475472495, -228717749741608570, 12293442592930, 19422465875, 2165053],[]⟩
def Q2 : Co := [-16123918712149077830763377186, -19906342678325168778752648, -9765220760768820852924, -2072459314977824872, -159373452755506]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[306272948460174319737389, 12863534071935670222555, -12694725651012283870, 3048125983427830, 274343389025, -116465537],[957507780705966319737389, 12863534071935670222555, -12694725651012283870, 3048125983427830, 274343389025, -116465537],[651234832245792000000000],[],[-419030393315385548181093, 12039529342751839277565, -13152161150495501010, 3072712868613690, 313188320775, -112135431],[-419030393315385548181093, 12039529342751839277565, -13152161150495501010, 3072712868613690, 313188320775, -112135431]⟩
def Q3 : Co := [13898615410344735730485946711038, -24996519874710608892091710216, 16191631980164617450124292, -4478789789454704802024, 444037048396809198]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[574618969628640000000000],[1225853801874432000000000],[651234832245792000000000],[-306272948460174319737389, -12863534071935670222555, 12694725651012283870, -3048125983427830, -274343389025, 116465537],[-725303341775559867918482, -824004729183830944990, -457435499483217140, 24586885185860, 38844931750, 4330106],[-359108187241736653959241, -507772192863355472495, -228717749741608570, 12293442592930, 19422465875, 2165053]⟩
def Q4 : Co := [-6542884858462049411412683673318, 12412729215051272574635339976, -8240064793350633727053012, 2252738733560540537064, -213524972875314678]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [1135064004673106880000000, 383079313085760000000]=true := by decide +kernel
def W0 : Co := [419030393315385548181093, -12039529342751839277565, 13152161150495501010, -3072712868613690, -313188320775, 112135431]
def W2 : Co := [359108187241736653959241, 507772192863355472495, 228717749741608570, -12293442592930, -19422465875, -2165053]
def W3 : Co := [180210323144760862626648, 2306980761815255646960, -2599607426712168240, 677599790895360, 53254546200, -25633584]
def W4 : Co := [126062625315413457110741, 10556553310120414575595, -10095118224300115630, 2370526192532470, 221088842825, -90831953]
def W7 : Co := [59922206073648894221852, -12547301535615194750060, 12923443400753892440, -3060419426020760, -293765854900, 114300484]
def W8 : Co := [208423815094816786040759, -316232536320475472495, -228717749741608570, 12293442592930, 19422465875, 2165053]
def W9 : Co := [232204438930406451818907, 12039529342751839277565, -13152161150495501010, 3072712868613690, 313188320775, -112135431]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W7,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,w7,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,0,w9,w7,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=1135064004673106880000000) (β:=383079313085760000000) (by decide) affine (f2.hold z.2.2.1)
end I27

namespace I28
def B : Int := 338762400
def P : Co := [80992, -185088, 294, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[101608504, -12274, 361],[300945608, -46478, -13],[199337104, -34204, -374],[],[],[]⟩
def Q0 : Co := [1085856232, -4590476]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[203217008, -24548, 722],[402554112, -58752, 348],[199337104, -34204, -374],[-101608504, 12274, -361],[-101608504, 12274, -361],[]⟩
def Q1 : Co := [1085856232, -4590476]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[298908000],[510095888, 971812, 722],[211187888, 971812, 722],[-203217008, 24548, -722],[-203217008, 24548, -722],[]⟩
def Q2 : Co := [-18042681808, -17723656]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[203217008, -24548, 722],[414404896, 947264, 1444],[338762400],[],[-199337104, 34204, 374],[-199337104, 34204, 374]⟩
def Q3 : Co := [-23422376008, 319124]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[298908000],[637670400],[338762400],[-75642496, -947264, -1444],[-414404896, -947264, -1444],[-211187888, -971812, -722]⟩
def Q4 : Co := [39293345352, 26585484]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [613757760, 1992720]=true := by decide +kernel
def W0 : Co := [199337104, -34204, -374]
def W2 : Co := [199337104, -34204, -374]
def W3 : Co := [101608504, -12274, 361]
def W4 : Co := [101608504, -12274, 361]
def W5 : Co := [11850784, 1006016, 1096]
def W8 : Co := [95690992, 24548, -722]
def W9 : Co := [127574512, -971812, -722]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,W9,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2+w5,0,0⟩ (support c)+
    dot ⟨w5,w9,0,0,0,w3+w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=613757760) (β:=1992720) (by decide) affine (f2.hold z.2.2.1)
end I28

end Quint05
