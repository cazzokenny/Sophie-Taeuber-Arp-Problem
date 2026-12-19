import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I203
def B : Int := 6528000
def P : Co := [9870625, -40842500, 406950, -1220, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[1152000],[7680000],[6528000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[5760000],[7392000],[1632000],[-1152000],[-1152000],[]⟩
def Q1 : Co := []
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[5760000],[8448125, -158475, 975, -1],[3263875, 196875, -975, 1],[-1152000],[-2784000],[-1632000]⟩
def Q2 : Co := [-572900, 49640, -68]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5184250, -355350, 1950, -2],[8448125, -158475, 975, -1],[6528000],[-1152000],[-4415875, -196875, 975, -1],[-3263875, -196875, 975, -1]⟩
def Q3 : Co := [1082475, -37230, 51]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[5760000],[12288000],[6528000],[-1920125, 158475, -975, 1],[-8448125, 158475, -975, 1],[-2688125, 158475, -975, 1]⟩
def Q4 : Co := [-509575, -12410, 17]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [11904000, 38400]=true := by decide +kernel
def W0 : Co := [1632000]
def W1 : Co := [1631875, 196875, -975, 1]
def W2 : Co := [4608000]
def W3 : Co := [3264125, -196875, 975, -1]
def W5 : Co := [4032250, -355350, 1950, -2]
def W8 : Co := [575750, 355350, -1950, 2]
def W9 : Co := [3264125, -196875, 975, -1]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],W3,[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W8 W9),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w1,0,w2⟩ (support c)+
    dot ⟨0,w9,0,w3,0,w5⟩ (support d)+
    dot ⟨0,0,0,0,w8+w9,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=11904000) (β:=38400) (by decide) affine (f2.hold z.2.2.1)
end I203

namespace I204
def B : Int := 2394960
def P : Co := [464635, -660787, 949, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[486635, -7192, -3],[2348048, -7636, -12],[2348048, -7636, -12],[],[],[]⟩
def Q0 : Co := [880277, 357]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2113200],[2733671, -148, -3],[620471, -148, -3],[-486635, 7192, 3],[-486635, 7192, 3],[]⟩
def Q1 : Co := [-217294, -102]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2113200],[3354142, -296, -6],[1240942, -296, -6],[-486635, 7192, 3],[-1107106, 7340, 6],[-620471, 148, 3]⟩
def Q2 : Co := [-217294, -102]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2113200],[3974613, -444, -9],[1861413, -444, -9],[-486635, 7192, 3],[-1727577, 7488, 9],[-1240942, 296, 6]⟩
def Q3 : Co := [-217294, -102]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2113200],[4508160],[2394960],[],[-2348048, 7636, 12],[-1861413, 444, 9]⟩
def Q4 : Co := [-228395, -51]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [4494072, 14088]=true := by decide +kernel
def W0 : Co := [620471, -148, -3]
def W1 : Co := [620471, -148, -3]
def W2 : Co := [1626565, 7192, 3]
def W3 : Co := [620471, -148, -3]
def W5 : Co := [1626565, 7192, 3]
def W6 : Co := [486635, -7192, -3]
def W9 : Co := [1626565, 7192, 3]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,W3,[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w6 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z6 : 0≤w6) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1,0,w2⟩ (support c)+
    dot ⟨0,0,w9,w3,0,w5⟩ (support d)+
    dot ⟨0,0,0,0,w6,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h6 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W6) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=4494072) (β:=14088) (by decide) affine (f3.hold z.2.2.2.1)
end I204

namespace I205
def B : Int := 147889141243200000
def P : Co := [-45894082584231, 51253721329158, -271131514785, -380442060, 1504935, 2598, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[36253135776044754, 1699288559220690, 110006401860, -16599857580, -24624630, -9222],[120555897615752004, 545499079781958, -999518500656, -7438485708, -9101124, -3114],[120555897615752004, 545499079781958, -999518500656, -7438485708, -9101124, -3114],[],[],[]⟩
def Q0 : Co := [108339000838456970988, 212026182178432536, -393264808546176, -1040754170520, -469381356]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[130490418744000000],[172641799663853625, -576894739719366, -554762451258, 4580685936, 7761753, 3054],[42151380919853625, -576894739719366, -554762451258, 4580685936, 7761753, 3054],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[]⟩
def Q1 : Co := [-83424397666798534500, 172770511548057804, 1714932468032364, 2502823822308, 957575592]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[130490418744000000],[214793180583707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[-78404516695898379, -1122393819501324, 444756049398, 12019171644, 16862877, 6168],[-42151380919853625, 576894739719366, 554762451258, -4580685936, -7761753, -3054]⟩
def Q2 : Co := [-83424397666798534500, 172770511548057804, 1714932468032364, 2502823822308, 957575592]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[130490418744000000],[248531235142297086, 269048268361728, -1036187301276, -1905199848, -892914, -40],[118040816398297086, 269048268361728, -1036187301276, -1905199848, -892914, -40],[-2515081217454918, -276450811420230, -36668800620, 5533285860, 8208210, 3074],[-120555897615752004, -545499079781958, 999518500656, 7438485708, 9101124, 3114],[-84302761839707250, 1153789479438732, 1109524902516, -9161371872, -15523506, -6108]⟩
def Q3 : Co := [82316120896675429344, -495615293577376128, -2699200113349824, -3524349754752, -1285128736]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[130490418744000000],[278379559987200000],[147889141243200000],[],[-120555897615752004, -545499079781958, 999518500656, 7438485708, 9101124, 3114],[-118040816398297086, -269048268361728, 1036187301276, 1905199848, 892914, 40]⟩
def Q4 : Co := [-23806326401535331332, -61951911697172016, -337400014168728, -440543719344, -160641092]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [289688729611680000, 869936124960000]=true := by decide +kernel
def W0 : Co := [42151380919853625, -576894739719366, -554762451258, 4580685936, 7761753, 3054]
def W1 : Co := [42151380919853625, -576894739719366, -554762451258, 4580685936, 7761753, 3054]
def W2 : Co := [94237282967955246, -1699288559220690, -110006401860, 16599857580, 24624630, 9222]
def W3 : Co := [33738054558589836, 1422837747800460, 73337601240, -11066571720, -16416420, -6148]
def W5 : Co := [94237282967955246, -1699288559220690, -110006401860, 16599857580, 24624630, 9222]
def W6 : Co := [2515081217454918, 276450811420230, 36668800620, -5533285860, -8208210, -3074]
def W9 : Co := [127975337526545082, -276450811420230, -36668800620, 5533285860, 8208210, 3074]
def L0 : Six Co := ⟨(plus W0 W1),(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w6 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z6 : 0≤w6) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1,0,w2⟩ (support c)+
    dot ⟨0,0,w9,0,w3,w5⟩ (support d)+
    dot ⟨0,0,0,0,w6,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h6 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W6) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=289688729611680000) (β:=869936124960000) (by decide) affine (f3.hold z.2.2.2.1)
end I205

namespace I206
def B : Int := 680
def P : Co := [1, -18, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 3 := by decide +kernel
def H0 : Six Co := ⟨[165, 15],[658, -2],[493, -17],[],[],[]⟩
def Q0 : Co := [-8670]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[600],[787, 17],[187, 17],[-165, -15],[-165, -15],[]⟩
def Q1 : Co := [-8670]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[435, -15],[928, -32],[493, -17],[-165, -15],[-352, -32],[-187, -17]⟩
def Q2 : Co := [34680]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[435, -15],[1115, -15],[680],[],[-493, 17],[-493, 17]⟩
def Q3 : Co := [-8670]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[600],[1280],[680],[-435, 15],[-622, -2],[-187, -17]⟩
def Q4 : Co := [-8670]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1244, 4]=true := by decide +kernel
def W0 : Co := [187, 17]
def W1 : Co := [306, -34]
def W2 : Co := [270, -30]
def W3 : Co := [165, 15]
def W5 : Co := [270, -30]
def W7 : Co := [165, 15]
def W8 : Co := [306, -34]
def W9 : Co := [187, 17]
def L0 : Six Co := ⟨(plus W0 W1),[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W7),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],(plus W8 W9),[],W7⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w7,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,w1,0,w2⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,0,w8+w9,0,w7⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=1244) (β:=4) (by decide) affine (f1.hold z.2.1)
end I206

namespace I207
def B : Int := 56800948577914345488211793599790561280000000000000000000000000
def P : Co := [61440503868377206425769951657984900000000, -152675734410352626950857631472498480000000, 1511767248843493642328109796092000000, -4670989314162736292197709600000, 1870297893068016390300000, 13546260283665144000, -16181403366800, -4568880, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[19254505503039429914159955207087887422711853778949811290000000, 459908542345577442767411476857791564011741829674618343000000, -3120440507830238075138817206098701515662670070005100000, 4344203933588886329581412375876953823444441150000, 7906990958081983624653865145154055204315000, -16160163817499997920837633970152369100, -1624552941688426427713125414570, 8698495622100784499405169],[38475111921936818221085546050625652269540187437464670670000000, 1324817672547680245831902182358093870893077835139041589000000, -9000595413352391673918416303020986356470514918607300000, 12559111437712530391800555323426316876890331450000, 22799843087882341073587661186721057677745000, -46684848354109139564940431816524179300, -4669212475033388066771764738110, 25130574445211000055651987],[38475111921936818221085546050625652269540187437464670670000000, 1324817672547680245831902182358093870893077835139041589000000, -9000595413352391673918416303020986356470514918607300000, 12559111437712530391800555323426316876890331450000, 22799843087882341073587661186721057677745000, -46684848354109139564940431816524179300, -4669212475033388066771764738110, 25130574445211000055651987],[],[],[]⟩
def Q0 : Co := [-7694331578010481815299644192063818213700453714540084891214935400454799867715000000, -112158846585383593231792591077017874335183516841630622413277191008210659949000000, 412447080403997763570915201712948387456392571841505695678194332761782750000, 221781824827922991737573301411073808155579572834861447792707753700000, -1238906839497688487892667175905195310365947740157840197778772500, 92391969081938309710963165125407295267172733640876677100, 682894830828393806709789879213116213094553230299085]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[50118484039336187195480994352756377600000000000000000000000000],[61792220284807847342308568181398935295235373899384763200000000, 55242077715980990384968788177632530326147653884813440000000, -360726110138322551498035315275118190517495291408000000, 473500363054128596943681804204544593442992000000, 921129786363609800373934248741107935200000, -1795643098390854197572470093932928000, -204446350031891216367611505600, 964912421091353442563520],[19220606418897388306925590843537764846828333658514859380000000, 864909130202102803064490705500302306881336005464423246000000, -5880154905522153598779599096922284840807844848602200000, 8214907504123644062219142947549363053445890300000, 14892852129800357448933796041567002473430000, -30524684536609141644102797846371810200, -3044659533344961639058639323540, 16432078823110215556246818],[-19254505503039429914159955207087887422711853778949811290000000, -459908542345577442767411476857791564011741829674618343000000, 3120440507830238075138817206098701515662670070005100000, -4344203933588886329581412375876953823444441150000, -7906990958081983624653865145154055204315000, 16160163817499997920837633970152369100, 1624552941688426427713125414570, -8698495622100784499405169],[-19254505503039429914159955207087887422711853778949811290000000, -459908542345577442767411476857791564011741829674618343000000, 3120440507830238075138817206098701515662670070005100000, -4344203933588886329581412375876953823444441150000, -7906990958081983624653865145154055204315000, 16160163817499997920837633970152369100, 1624552941688426427713125414570, -8698495622100784499405169],[]⟩
def Q1 : Co := [-2550381774124260415373948768786519758164510430589453692853154400936795999624000000, 161570170816627719835136440190100406646355516952964360462836190573742567233600000, -598574816577035291063931566242675846536379922558180152257770505755479600000, -317990510530018435467485061271739903028478210594307968716411067680000, 1798324187804381238282078399137905672235624376130548080720244000, -136665238867307950494498358427160271741715374347381433440, -991859272732903604005606627364966582150242135193544]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[50118484039336187195480994352756377600000000000000000000000000],[95559242901667663586050429232588826624000000000000000000000000],[45440758862331476390569434879832449024000000000000000000000000],[-16351461422476370951739133301566486271235373899384763200000000, -55242077715980990384968788177632530326147653884813440000000, 360726110138322551498035315275118190517495291408000000, -473500363054128596943681804204544593442992000000, -921129786363609800373934248741107935200000, 1795643098390854197572470093932928000, 204446350031891216367611505600, -964912421091353442563520],[-61792220284807847342308568181398935295235373899384763200000000, -55242077715980990384968788177632530326147653884813440000000, 360726110138322551498035315275118190517495291408000000, -473500363054128596943681804204544593442992000000, -921129786363609800373934248741107935200000, 1795643098390854197572470093932928000, 204446350031891216367611505600, -964912421091353442563520],[-11673736245471660146827573828642557695235373899384763200000000, -55242077715980990384968788177632530326147653884813440000000, 360726110138322551498035315275118190517495291408000000, -473500363054128596943681804204544593442992000000, -921129786363609800373934248741107935200000, 1795643098390854197572470093932928000, 204446350031891216367611505600, -964912421091353442563520]⟩
def Q2 : Co := [415268775746380392261922557825687857715393275406859349884722415785048499200000000, -338396718963233175251155563689297143246200804196494074854202225304698880000000, 1077798652698036040104938379470134721794254097436912222345312647680000000, 723250016954212060734593404357230840247880375540018627986944000000, -3229715945413639099256049135051995592348219581184374515200000, 147537383904324448995688927928912329082480324938752000, 1758661296266490613975998964149420878779665715200]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[42571613865910459035382977337861170448407040240869903820000000, -809667052486121812679521917322669776555188351579609806000000, 5519428795383831047281563781647166650290349557194200000, -7741407141069515465275461143344818460002898300000, -13971722343436747648559861792825894538230000, 28729041438218287446530327752438882200, 2840213183313070422691027817940, -15467166402018862113683298],[61792220284807847342308568181398935295235373899384763200000000, 55242077715980990384968788177632530326147653884813440000000, -360726110138322551498035315275118190517495291408000000, 473500363054128596943681804204544593442992000000, 921129786363609800373934248741107935200000, -1795643098390854197572470093932928000, -204446350031891216367611505600, 964912421091353442563520],[45440758862331476390569434879832449024000000000000000000000000],[],[-38475111921936818221085546050625652269540187437464670670000000, -1324817672547680245831902182358093870893077835139041589000000, 9000595413352391673918416303020986356470514918607300000, -12559111437712530391800555323426316876890331450000, -22799843087882341073587661186721057677745000, 46684848354109139564940431816524179300, 4669212475033388066771764738110, -25130574445211000055651987],[-19220606418897388306925590843537764846828333658514859380000000, -864909130202102803064490705500302306881336005464423246000000, 5880154905522153598779599096922284840807844848602200000, -8214907504123644062219142947549363053445890300000, -14892852129800357448933796041567002473430000, 30524684536609141644102797846371810200, 3044659533344961639058639323540, -16432078823110215556246818]⟩
def Q3 : Co := [9829444576388361838411670403024650114149570869722679234183367385606547368139000000, -49072927512280893428092693549393235167925799307137243974704797340227208404600000, 185049937520339491452911426150257324358193096619237544357230860346016850000, 95485435685141231669177166456308864032650757383906502295716369980000, -556187632361279111290155174097658366277328416391523508426271500, 44125732401465316334539504373824064145460160381566004340, 307205780608243306681840749187700948176909239179259]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[50118484039336187195480994352756377600000000000000000000000000],[106919432617250532683692787952546938880000000000000000000000000],[56800948577914345488211793599790561280000000000000000000000000],[],[-45440758862331476390569434879832449024000000000000000000000000],[-45440758862331476390569434879832449024000000000000000000000000]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [92622299736962563016395242963517302896640000000000000000000000, 334123226928907914636539962351709184000000000000000000000]=true := by decide +kernel
def W0 : Co := [19220606418897388306925590843537764846828333658514859380000000, 864909130202102803064490705500302306881336005464423246000000, -5880154905522153598779599096922284840807844848602200000, 8214907504123644062219142947549363053445890300000, 14892852129800357448933796041567002473430000, -30524684536609141644102797846371810200, -3044659533344961639058639323540, 16432078823110215556246818]
def W2 : Co := [7546870173425728160098017014895207151592959759130096180000000, 809667052486121812679521917322669776555188351579609806000000, -5519428795383831047281563781647166650290349557194200000, 7741407141069515465275461143344818460002898300000, 13971722343436747648559861792825894538230000, -28729041438218287446530327752438882200, -2840213183313070422691027817940, 15467166402018862113683298]
def W3 : Co := [19254505503039429914159955207087887422711853778949811290000000, 459908542345577442767411476857791564011741829674618343000000, -3120440507830238075138817206098701515662670070005100000, 4344203933588886329581412375876953823444441150000, 7906990958081983624653865145154055204315000, -16160163817499997920837633970152369100, -1624552941688426427713125414570, 8698495622100784499405169]
def W4 : Co := [23317108362871029121223022130773283025695186461920092530000000, -1269575594831699255446933394180461340566930181254228149000000, 8639869303214069122420380987745868165953019627199300000, -12085611074658401794856873519221772283447339450000, -21878713301518731273213726937979949742545000, 44889205255718285367367961722591251300, 4464766125001496850404153232510, -24165662024119646613088467]
def W5 : Co := [26220152443434088083643844036294684177171666341485140620000000, -864909130202102803064490705500302306881336005464423246000000, 5880154905522153598779599096922284840807844848602200000, -8214907504123644062219142947549363053445890300000, -14892852129800357448933796041567002473430000, 30524684536609141644102797846371810200, 3044659533344961639058639323540, -16432078823110215556246818]
def W8 : Co := [33767022616859816243741861051189891328764626100615236800000000, -55242077715980990384968788177632530326147653884813440000000, 360726110138322551498035315275118190517495291408000000, -473500363054128596943681804204544593442992000000, -921129786363609800373934248741107935200000, 1795643098390854197572470093932928000, 204446350031891216367611505600, -964912421091353442563520]
def W9 : Co := [16351461422476370951739133301566486271235373899384763200000000, 55242077715980990384968788177632530326147653884813440000000, -360726110138322551498035315275118190517495291408000000, 473500363054128596943681804204544593442992000000, 921129786363609800373934248741107935200000, -1795643098390854197572470093932928000, -204446350031891216367611505600, 964912421091353442563520]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,[],(plus W2 W5),[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,W9,[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],[],(plus W8 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,0,w2+w5,0⟩ (support c)+
    dot ⟨0,w5,w9,0,w3,w4⟩ (support d)+
    dot ⟨0,0,0,0,0,w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=92622299736962563016395242963517302896640000000000000000000000) (β:=334123226928907914636539962351709184000000000000000000000) (by decide) affine (f1.hold z.2.1)
end I207

end Quint05
