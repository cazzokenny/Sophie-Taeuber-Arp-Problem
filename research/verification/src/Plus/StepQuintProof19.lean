import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I115
def B : Int := 147889141243200000
def P : Co := [-45894082584231, 51253721329158, -271131514785, -380442060, 1504935, 2598, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[36253135776044754, 1699288559220690, 110006401860, -16599857580, -24624630, -9222],[120555897615752004, 545499079781958, -999518500656, -7438485708, -9101124, -3114],[120555897615752004, 545499079781958, -999518500656, -7438485708, -9101124, -3114],[],[],[]⟩
def Q0 : Co := [108339000838456970988, 212026182178432536, -393264808546176, -1040754170520, -469381356]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[125523158179876002, 272749539890979, -499759250328, -3719242854, -4550562, -1557],[125523158179876002, 272749539890979, -499759250328, -3719242854, -4550562, -1557],[84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[]⟩
def Q1 : Co := [-83424397666798534500, 172770511548057804, 1714932468032364, 2502823822308, 957575592]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[130490418744000000],[214793180583707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[-41220396340168752, -1426539019329711, -609765652188, 12880614726, 20074068, 7665],[-125523158179876002, -272749539890979, 499759250328, 3719242854, 4550562, 1557],[]⟩
def Q2 : Co := [-83424397666798534500, 172770511548057804, 1714932468032364, 2502823822308, 957575592]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[130490418744000000],[248531235142297086, 269048268361728, -1036187301276, -1905199848, -892914, -40],[118040816398297086, 269048268361728, -1036187301276, -1905199848, -892914, -40],[-2515081217454918, -276450811420230, -36668800620, 5533285860, 8208210, 3074],[-120555897615752004, -545499079781958, 999518500656, 7438485708, 9101124, 3114],[-84302761839707250, 1153789479438732, 1109524902516, -9161371872, -15523506, -6108]⟩
def Q3 : Co := [82316120896675429344, -495615293577376128, -2699200113349824, -3524349754752, -1285128736]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[130490418744000000],[278379559987200000],[147889141243200000],[],[-120555897615752004, -545499079781958, 999518500656, 7438485708, 9101124, 3114],[-118040816398297086, -269048268361728, 1036187301276, 1905199848, 892914, 40]⟩
def Q4 : Co := [-23806326401535331332, -61951911697172016, -337400014168728, -440543719344, -160641092]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [289688729611680000, 869936124960000]=true := by decide +kernel
def W0 : Co := [84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108]
def W2 : Co := [84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108]
def W3 : Co := [33738054558589836, 1422837747800460, 73337601240, -11066571720, -16416420, -6148]
def W4 : Co := [4967260564123998, -272749539890979, 499759250328, 3719242854, 4550562, 1557]
def W5 : Co := [89270022403831248, -1426539019329711, -609765652188, 12880614726, 20074068, 7665]
def W6 : Co := [2515081217454918, 276450811420230, 36668800620, -5533285860, -8208210, -3074]
def W9 : Co := [127975337526545082, -276450811420230, -36668800620, 5533285860, 8208210, 3074]
def L0 : Six Co := ⟨W0,(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z9 : 0≤w9) :
    dot ⟨w0,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,0,w2,0⟩ (support c)+
    dot ⟨0,0,w9,0,w3,w4+w5⟩ (support d)+
    dot ⟨0,0,0,0,w6,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=289688729611680000) (β:=869936124960000) (by decide) affine (f3.hold z.2.2.2.1)
end I115

namespace I116
def B : Int := 255
def P : Co := [-1313, 1790, 25]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[77, 5],[179, 5],[179, 5],[],[],[]⟩
def Q0 : Co := [17]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[225],[250, -5],[102],[-77, -5],[-77, -5],[]⟩
def Q1 : Co := [-17]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[225],[429],[204],[-148, 5],[-250, 5],[-25, 5]⟩
def Q2 : Co := [17]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[148, -5],[352, -5],[204],[],[-179, -5],[-102]⟩
def Q3 : Co := [-17]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[225],[480],[255],[],[-204],[-204]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [435, 15]=true := by decide +kernel
def W0 : Co := [102]
def W2 : Co := [77, 5]
def W3 : Co := [77, 5]
def W4 : Co := [71, -10]
def W5 : Co := [102]
def W8 : Co := [77, 5]
def W9 : Co := [148, -5]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],W9,[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],[],(plus W8 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,w2,0⟩ (support c)+
    dot ⟨w5,0,w9,0,w3,w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=435) (β:=15) (by decide) affine (f2.hold z.2.2.1)
end I116

namespace I118
def B : Int := 11191559626826219520000
def P : Co := [105904001515240000, -175289477299819200, 334089812764656, -246496080544, 87800796, -15084, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[2985364521037163892800, -55435567771433196000, 74321615744181280, -35912514213040, 7400794740, -551030],[10299717902752797632800, 231645939106476154800, -305405471793375664, 144959222086552, -29351677062, 2149199],[7314353381715633740000, 287081506877909350800, -379727087537556944, 180871736299592, -36752471802, 2700229],[],[],[]⟩
def Q0 : Co := [-85753743309341272465524800, 3036429081243309935227200, -2367143175791058001280, 604926746263206960, -50588844319580]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[9283977718257932532800, 523978630951096884000, -752585702652789728, 384564334468304, -83420757324, 6500698],[9283977718257932532800, 523978630951096884000, -752585702652789728, 384564334468304, -83420757324, 6500698],[6298613197220768640000, 579414198722530080000, -826907318396971008, 420476848681344, -90821552064, 7051728],[-2985364521037163892800, 55435567771433196000, -74321615744181280, 35912514213040, -7400794740, 551030],[-2985364521037163892800, 55435567771433196000, -74321615744181280, 35912514213040, -7400794740, 551030],[]⟩
def Q1 : Co := [-727763452208053702318080000, -32917301034295436378726400, 30698913616687323214848, -9023900724943358976, 845356752361728]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[9874905553081958400000],[13342075307330406020000, 188044826670475642800, -298536999371051504, 167780083955672, -39267490782, 3249439],[7314353381715633740000, 287081506877909350800, -379727087537556944, 180871736299592, -36752471802, 2700229],[-2985364521037163892800, 55435567771433196000, -74321615744181280, 35912514213040, -7400794740, 551030],[-9283977718257932532800, -523978630951096884000, 752585702652789728, -384564334468304, 83420757324, -6500698],[]⟩
def Q2 : Co := [337978644393871151731404800, 30592572920247272434939200, -28202923790227245148768, 8388590486091634416, -799895645651848]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[6027721925614772280000, -99036680207433708000, 81190088166505440, -13091652343920, -2515018980, 549210],[17219281552440991800000, -99036680207433708000, 81190088166505440, -13091652343920, -2515018980, 549210],[11191559626826219520000],[],[-7314353381715633740000, -287081506877909350800, 379727087537556944, -180871736299592, 36752471802, -2700229],[-7314353381715633740000, -287081506877909350800, 379727087537556944, -180871736299592, 36752471802, -2700229]⟩
def Q3 : Co := [406957955196816723898680000, -5243230752593522007648000, 1471280605679483651040, 156620636022155520, -50421754149060]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[9874905553081958400000],[21066465179908177920000],[11191559626826219520000],[-6027721925614772280000, 99036680207433708000, -81190088166505440, 13091652343920, 2515018980, -549210],[-13342075307330406020000, -188044826670475642800, 298536999371051504, -167780083955672, 39267490782, -3249439],[-3467169754248447620000, -188044826670475642800, 298536999371051504, -167780083955672, 39267490782, -3249439]⟩
def Q4 : Co := [68580595926707099153520000, 4531529785398376016208000, -1600127256348503715840, -126237143433637920, 55549491758760]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [18261992002832901734400, 6583270368721305600]=true := by decide +kernel
def W0 : Co := [6298613197220768640000, 579414198722530080000, -826907318396971008, 420476848681344, -90821552064, 7051728]
def W1 : Co := [1015740184494865100000, -292332691844620729200, 447180230859414064, -239605112381752, 54069080262, -4351499]
def W2 : Co := [6298613197220768640000, 579414198722530080000, -826907318396971008, 420476848681344, -90821552064, 7051728]
def W3 : Co := [2985364521037163892800, -55435567771433196000, 74321615744181280, -35912514213040, 7400794740, -551030]
def W5 : Co := [3042357404577608387200, -43601112436000512000, 6868472422324160, 22820861869120, -9915813720, 1100240]
def W8 : Co := [3847183627467186120000, 99036680207433708000, -81190088166505440, 13091652343920, 2515018980, -549210]
def W9 : Co := [3877206245110585780000, -287081506877909350800, 379727087537556944, -180871736299592, 36752471802, -2700229]
def L0 : Six Co := ⟨(plus W0 W1),[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W1,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w1,w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,0,w9,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=18261992002832901734400) (β:=6583270368721305600) (by decide) affine (f2.hold z.2.2.1)
end I118

namespace I120
def B : Int := 452201952960000000000
def P : Co := [1391021872771441216, -1644132668888651456, 1353312105133040, -224790261920, -48778660, 8404, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[96557505737718599328, -13647069859563816240, 6594528674617680, 383314026120, -275155710, -24303],[472506403559506199776, -4637690336121272080, 2198176224872560, 127771342040, -91718570, -8101],[452201952960000000000],[],[],[]⟩
def Q0 : Co := [114155020230242704380352, 878400629222965293312, -114903057351834848, -63546114099648, -4462581668]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[399001723200000000000],[518245278311259376448, -5102552441715964640, 2726107144722080, 109440727120, -123181660, -10598],[119243555111259376448, -5102552441715964640, 2726107144722080, 109440727120, -123181660, -10598],[-96557505737718599328, 13647069859563816240, -6594528674617680, -383314026120, 275155710, 24303],[-96557505737718599328, 13647069859563816240, -6594528674617680, -383314026120, 275155710, 24303],[]⟩
def Q1 : Co := [-521797202256126613056, 1438565559019834241664, -280866191060036256, -127337582516256, -8757148596]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[353262848448246823328, 464862105594692560, -527930919849520, 18330614920, 31463090, 2497],[472506403559506199776, -4637690336121272080, 2198176224872560, 127771342040, -91718570, -8101],[375948897821787600448, 9009379523442544160, -4396352449745120, -255542684080, 183437140, 16202],[-96557505737718599328, 13647069859563816240, -6594528674617680, -383314026120, 275155710, 24303],[-215801060848977975776, 18749622301279780880, -9320635819339760, -492754753240, 398337370, 34901],[-119243555111259376448, 5102552441715964640, -2726107144722080, -109440727120, 123181660, 10598]⟩
def Q2 : Co := [-76677354295167088000000, -2084122434719779200000, 375636529966880000, 176777538240000, 12210080000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[277009793310034423776, 9474241629037236720, -4924283369594640, -237212069160, 214900230, 18699],[729211746270034423776, 9474241629037236720, -4924283369594640, -237212069160, 214900230, 18699],[452201952960000000000],[-20304450599506199776, 4637690336121272080, -2198176224872560, -127771342040, 91718570, 8101],[-472506403559506199776, 4637690336121272080, -2198176224872560, -127771342040, 91718570, 8101],[-195496610249471776000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]⟩
def Q3 : Co := [-76677354295167088000000, -2084122434719779200000, 375636529966880000, 176777538240000, 12210080000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[399001723200000000000],[851203676160000000000],[452201952960000000000],[-277009793310034423776, -9474241629037236720, 4924283369594640, 237212069160, -214900230, -18699],[-472506403559506199776, 4637690336121272080, -2198176224872560, -127771342040, 91718570, 8101],[-119243555111259376448, 5102552441715964640, -2726107144722080, -109440727120, 123181660, 10598]⟩
def Q4 : Co := [39721485562347598232704, 1851278681196758865024, -355503811521888896, -162671379864096, -11200429736]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H4) [833647600339200000000, 266001148800000000]=true := by decide +kernel
def W0 : Co := [119243555111259376448, -5102552441715964640, 2726107144722080, 109440727120, -123181660, -10598]
def W1 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def W2 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def W3 : Co := [76253055138212399552, -9009379523442544160, 4396352449745120, 255542684080, -183437140, -16202]
def W5 : Co := [180452287572315824448, 23121311488601052960, -11518812044212320, -620526095280, 490055940, 43002]
def W7 : Co := [45738874751753176672, -464862105594692560, 527930919849520, -18330614920, -31463090, -2497]
def W8 : Co := [76253055138212399552, -9009379523442544160, 4396352449745120, 255542684080, -183437140, -16202]
def W9 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def L0 : Six Co := ⟨(plus W0 W1),W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W7),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],(plus W5 W8),[],W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],(plus W3 W5),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,W7⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5+w8,0,w1,0,w2⟩ (support c)+
    dot ⟨w9,0,0,0,w3+w5,0⟩ (support d)+
    dot ⟨0,0,0,w9,w8,w7⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=833647600339200000000) (β:=266001148800000000) (by decide) affine (f4.hold z.2.2.2.2)
end I120

namespace I121
def B : Int := 452201952960000000000
def P : Co := [1391021872771441216, -1644132668888651456, 1353312105133040, -224790261920, -48778660, 8404, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[96557505737718599328, -13647069859563816240, 6594528674617680, 383314026120, -275155710, -24303],[472506403559506199776, -4637690336121272080, 2198176224872560, 127771342040, -91718570, -8101],[452201952960000000000],[],[],[]⟩
def Q0 : Co := [114155020230242704380352, 878400629222965293312, -114903057351834848, -63546114099648, -4462581668]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[399001723200000000000],[518245278311259376448, -5102552441715964640, 2726107144722080, 109440727120, -123181660, -10598],[119243555111259376448, -5102552441715964640, 2726107144722080, 109440727120, -123181660, -10598],[-96557505737718599328, 13647069859563816240, -6594528674617680, -383314026120, 275155710, 24303],[-96557505737718599328, 13647069859563816240, -6594528674617680, -383314026120, 275155710, 24303],[]⟩
def Q1 : Co := [-521797202256126613056, 1438565559019834241664, -280866191060036256, -127337582516256, -8757148596]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[353262848448246823328, 464862105594692560, -527930919849520, 18330614920, 31463090, 2497],[472506403559506199776, -4637690336121272080, 2198176224872560, 127771342040, -91718570, -8101],[375948897821787600448, 9009379523442544160, -4396352449745120, -255542684080, 183437140, 16202],[-96557505737718599328, 13647069859563816240, -6594528674617680, -383314026120, 275155710, 24303],[-215801060848977975776, 18749622301279780880, -9320635819339760, -492754753240, 398337370, 34901],[-119243555111259376448, 5102552441715964640, -2726107144722080, -109440727120, 123181660, 10598]⟩
def Q2 : Co := [-76677354295167088000000, -2084122434719779200000, 375636529966880000, 176777538240000, 12210080000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[399001723200000000000],[594498333449471776000, -14111931965158508800, 7122459594467200, 364983411200, -306618800, -26800],[452201952960000000000],[-20304450599506199776, 4637690336121272080, -2198176224872560, -127771342040, 91718570, 8101],[-472506403559506199776, 4637690336121272080, -2198176224872560, -127771342040, 91718570, 8101],[-119243555111259376448, 5102552441715964640, -2726107144722080, -109440727120, 123181660, 10598]⟩
def Q3 : Co := [39721485562347598232704, 1851278681196758865024, -355503811521888896, -162671379864096, -11200429736]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[399001723200000000000],[851203676160000000000],[452201952960000000000],[-142296380489471776000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800],[-594498333449471776000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800],[-195496610249471776000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]⟩
def Q4 : Co := [-76677354295167088000000, -2084122434719779200000, 375636529966880000, 176777538240000, 12210080000]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [833647600339200000000, 266001148800000000]=true := by decide +kernel
def W0 : Co := [119243555111259376448, -5102552441715964640, 2726107144722080, 109440727120, -123181660, -10598]
def W1 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def W2 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def W3 : Co := [76253055138212399552, -9009379523442544160, 4396352449745120, 255542684080, -183437140, -16202]
def W4 : Co := [45738874751753176672, -464862105594692560, 527930919849520, -18330614920, -31463090, -2497]
def W5 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def W9 : Co := [256705342710528224000, 14111931965158508800, -7122459594467200, -364983411200, 306618800, 26800]
def L0 : Six Co := ⟨(plus W0 W1),W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W4),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],(plus W3 W5),W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w4,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1,0,w2⟩ (support c)+
    dot ⟨0,w9,0,0,w3+w5,w4⟩ (support d)+
    dot ⟨0,0,0,0,w9,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 1 c d) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=833647600339200000000) (β:=266001148800000000) (by decide) affine (f3.hold z.2.2.2.1)
end I121

end Quint05
