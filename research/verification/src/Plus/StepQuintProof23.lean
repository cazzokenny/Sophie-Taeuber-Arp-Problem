import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I140
def B : Int := 154557351349776000
def P : Co := [-142344365, 232562886, -19970601, -215716, 14181, 246, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[43588034013131280, 15982704755306928, 25045228016064, -17588813559552, -283326849360, -1142795952],[103055763637041960, 3221748304993296, -88408496745552, -6389394699264, -84716304120, -313547664],[103055763637041960, 3221748304993296, -88408496745552, -6389394699264, -84716304120, -313547664],[],[],[]⟩
def Q0 : Co := [160866900142455643203824640, 2259211368143618353338624, -105085193315667612901632, -2231962753447625428224, -10018789954368258816]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[136374133543920000],[195841863167830680, -12760956450313632, -113453724761616, 11199418860288, 198610545240, 829248288],[59467729623910680, -12760956450313632, -113453724761616, 11199418860288, 198610545240, 829248288],[-43588034013131280, -15982704755306928, -25045228016064, 17588813559552, 283326849360, 1142795952],[-43588034013131280, -15982704755306928, -25045228016064, 17588813559552, 283326849360, 1142795952],[]⟩
def Q1 : Co := [-311052889056019058893359360, 1640084555076822707860224, 473739485400252842151168, 7779025973229840389376, 32220493948797225984]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[136374133543920000],[227931088810894200, 924716354200320, -96756906084240, -526456846080, 9725979000, 67384320],[91556955266974200, 924716354200320, -96756906084240, -526456846080, 9725979000, 67384320],[-11498808370067760, -2297031950792976, -8348409338688, 5862937853184, 94442283120, 380931984],[-103055763637041960, -3221748304993296, 88408496745552, 6389394699264, 84716304120, 313547664],[-59467729623910680, 12760956450313632, 113453724761616, -11199418860288, -198610545240, -829248288]⟩
def Q2 : Co := [172749215806359869258864640, -3466040820640392054398976, -327692704075186870444032, -4930722862028635521024, -19734847995047970816]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[68974656893290475, -194688240182030, 33625521979160, 425631790070, 505907125, -6232180],[223532008243066475, -194688240182030, 33625521979160, 425631790070, 505907125, -6232180],[154557351349776000],[],[-103055763637041960, -3221748304993296, 88408496745552, 6389394699264, 84716304120, 313547664],[-91556955266974200, -924716354200320, 96756906084240, 526456846080, -9725979000, -67384320]⟩
def Q3 : Co := [-15237770037510560333047920, -422080253197474511585472, -41775845541284975782704, -618951018982976286528, -2452577658192797952]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[136374133543920000],[290931484893696000],[154557351349776000],[-68974656893290475, 194688240182030, -33625521979160, -425631790070, -505907125, 6232180],[-160531612160264675, -730028114018290, 63131384105080, 100825056010, -10231886125, -61152140],[-91556955266974200, -924716354200320, 96756906084240, 526456846080, -9725979000, -67384320]⟩
def Q4 : Co := [-7325456855285893236282000, -11174849382574495214400, 814257531886616977200, 2610661229396846400, -14278341188198400]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [281839875990768000, 9091608902928000]=true := by decide +kernel
def W0 : Co := [59467729623910680, -12760956450313632, -113453724761616, 11199418860288, 198610545240, 829248288]
def W1 : Co := [32089225643063520, 13685672804513952, 16696818677376, -11725875706368, -188884566240, -761863968]
def W2 : Co := [92786099530788720, -15982704755306928, -25045228016064, 17588813559552, 283326849360, 1142795952]
def W3 : Co := [11498808370067760, 2297031950792976, 8348409338688, -5862937853184, -94442283120, -380931984]
def W5 : Co := [57475848523222715, -2491720190975006, 25277112640472, 6288569643254, 94948190245, 374699804]
def W8 : Co := [67399476650629525, 194688240182030, -33625521979160, -425631790070, -505907125, 6232180]
def W9 : Co := [63000396082801800, -924716354200320, 96756906084240, 526456846080, -9725979000, -67384320]
def L0 : Six Co := ⟨W0,(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W1,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w1,w2⟩ (support c)+
    dot ⟨w9,0,0,0,w3,w5⟩ (support d)+
    dot ⟨0,0,0,w9,0,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=281839875990768000) (β:=9091608902928000) (by decide) affine (f2.hold z.2.2.1)
end I140

namespace I141
def B : Int := 154557351349776000
def P : Co := [-142344365, 232562886, -19970601, -215716, 14181, 246, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[43588034013131280, 15982704755306928, 25045228016064, -17588813559552, -283326849360, -1142795952],[103055763637041960, 3221748304993296, -88408496745552, -6389394699264, -84716304120, -313547664],[103055763637041960, 3221748304993296, -88408496745552, -6389394699264, -84716304120, -313547664],[],[],[]⟩
def Q0 : Co := [160866900142455643203824640, 2259211368143618353338624, -105085193315667612901632, -2231962753447625428224, -10018789954368258816]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[136374133543920000],[195841863167830680, -12760956450313632, -113453724761616, 11199418860288, 198610545240, 829248288],[59467729623910680, -12760956450313632, -113453724761616, 11199418860288, 198610545240, 829248288],[-43588034013131280, -15982704755306928, -25045228016064, 17588813559552, 283326849360, 1142795952],[-43588034013131280, -15982704755306928, -25045228016064, 17588813559552, 283326849360, 1142795952],[]⟩
def Q1 : Co := [-311052889056019058893359360, 1640084555076822707860224, 473739485400252842151168, 7779025973229840389376, 32220493948797225984]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[136374133543920000],[227931088810894200, 924716354200320, -96756906084240, -526456846080, 9725979000, 67384320],[91556955266974200, 924716354200320, -96756906084240, -526456846080, 9725979000, 67384320],[-11498808370067760, -2297031950792976, -8348409338688, 5862937853184, 94442283120, 380931984],[-103055763637041960, -3221748304993296, 88408496745552, 6389394699264, 84716304120, 313547664],[-59467729623910680, 12760956450313632, 113453724761616, -11199418860288, -198610545240, -829248288]⟩
def Q2 : Co := [172749215806359869258864640, -3466040820640392054398976, -327692704075186870444032, -4930722862028635521024, -19734847995047970816]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[100474854934691375, -657046417282190, 82003975021280, 688860213110, -4357082375, -39924340],[192031810201665575, 267669936918130, -14752931062960, 162403367030, 5368896625, 27459980],[154557351349776000],[],[-103055763637041960, -3221748304993296, 88408496745552, 6389394699264, 84716304120, 313547664],[-91556955266974200, -924716354200320, 96756906084240, 526456846080, -9725979000, -67384320]⟩
def Q3 : Co := [-15237770037510560333047920, -422080253197474511585472, -41775845541284975782704, -618951018982976286528, -2452577658192797952]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[136374133543920000],[290931484893696000],[154557351349776000],[-37474458851889575, -267669936918130, 14752931062960, -162403367030, -5368896625, -27459980],[-192031810201665575, -267669936918130, 14752931062960, -162403367030, -5368896625, -27459980],[-91556955266974200, -924716354200320, 96756906084240, 526456846080, -9725979000, -67384320]⟩
def Q4 : Co := [-7325456855285893236282000, -11174849382574495214400, 814257531886616977200, 2610661229396846400, -14278341188198400]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [281839875990768000, 9091608902928000]=true := by decide +kernel
def W0 : Co := [59467729623910680, -12760956450313632, -113453724761616, 11199418860288, 198610545240, 829248288]
def W1 : Co := [32089225643063520, 13685672804513952, 16696818677376, -11725875706368, -188884566240, -761863968]
def W2 : Co := [92786099530788720, -15982704755306928, -25045228016064, 17588813559552, 283326849360, 1142795952]
def W3 : Co := [11498808370067760, 2297031950792976, 8348409338688, -5862937853184, -94442283120, -380931984]
def W5 : Co := [88976046564623615, -2954078368075166, 73655565682592, 6551798066294, 90085200745, 341007644]
def W8 : Co := [35899278609228625, 657046417282190, -82003975021280, -688860213110, 4357082375, 39924340]
def W9 : Co := [63000396082801800, -924716354200320, 96756906084240, 526456846080, -9725979000, -67384320]
def L0 : Six Co := ⟨W0,(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W1,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w1,w2⟩ (support c)+
    dot ⟨0,w9,0,0,w3,w5⟩ (support d)+
    dot ⟨0,0,0,0,w9,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=281839875990768000) (β:=9091608902928000) (by decide) affine (f2.hold z.2.2.1)
end I141

namespace I142
def B : Int := 20571873484320
def P : Co := [-228855317, 427194042, -20627145, -507164, 9741, 234, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[9659653987740, 1057655351580, 22552796400, -936232800, -21173100, -92220],[12204456444348, 374758190889, 2323182570, -448094112, -8009682, -32505],[12204456444348, 374758190889, 2323182570, -448094112, -8009682, -32505],[],[],[]⟩
def Q0 : Co := [512006166014099760, 18059437650434760, -88701864070680, -7891738880040, -42658205400]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[18151653074400],[28071084981486, -836966645592, -29182829460, 508160976, 15740286, 73320],[9919431907086, -836966645592, -29182829460, 508160976, 15740286, 73320],[-9659653987740, -1057655351580, -22552796400, 936232800, 21173100, 92220],[-9659653987740, -1057655351580, -22552796400, 936232800, 21173100, 92220],[]⟩
def Q1 : Co := [-1419261566495494320, -34689329019303120, 1707426018405360, 48340295372880, 229893393600]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[18151653074400],[34107484238326, 271506990448, -14147631860, -115994224, 1624886, 11840],[15955831163926, 271506990448, -14147631860, -115994224, 1624886, 11840],[-3623254730900, 50818284460, -7517598800, 312077600, 7057700, 30740],[-19579085894826, -220688705988, 6630033060, 428071824, 5432814, 18900],[-9919431907086, 836966645592, 29182829460, -508160976, -15740286, -73320]⟩
def Q2 : Co := [772918913465148800, -1270707805836800, -1360019813568000, -28939393433600, -128512873600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[9659653987740, 1057655351580, 22552796400, -936232800, -21173100, -92220],[19579085894826, 220688705988, -6630033060, -428071824, -5432814, -18900],[19579085894826, 220688705988, -6630033060, -428071824, -5432814, -18900],[],[-12204456444348, -374758190889, -2323182570, 448094112, 8009682, 32505],[-2544802456608, 682897160691, 20229613830, -488138688, -13163418, -59715]⟩
def Q3 : Co := [512006166014099760, 18059437650434760, -88701864070680, -7891738880040, -42658205400]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[18151653074400],[38723526558720],[20571873484320],[],[-19579085894826, -220688705988, 6630033060, 428071824, 5432814, 18900],[-15955831163926, -271506990448, 14147631860, 115994224, -1624886, -11840]⟩
def Q4 : Co := [-377669678997854000, -158838475729600, -170002476696000, -3617424179200, -16064109200]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [35093195943840, 1210110204960]=true := by decide +kernel
def W0 : Co := [2544802456608, -682897160691, -20229613830, 488138688, 13163418, 59715]
def W2 : Co := [8491999086660, -1057655351580, -22552796400, 936232800, 21173100, 92220]
def W3 : Co := [9659653987740, 1057655351580, 22552796400, -936232800, -21173100, -92220]
def W4 : Co := [7374629450478, -154069484901, -8953215630, 20022288, 2576868, 13605]
def W5 : Co := [6036399256840, 1108473636040, 15035197600, -624155200, -14115400, -61480]
def W8 : Co := [14528398343500, 50818284460, -7517598800, 312077600, 7057700, 30740]
def W9 : Co := [3623254730900, -50818284460, 7517598800, -312077600, -7057700, -30740]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,(plus W5 W9),[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,0,w5,w2⟩ (support c)+
    dot ⟨w4,w5+w9,0,0,w3,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=35093195943840) (β:=1210110204960) (by decide) affine (f2.hold z.2.2.1)
end I142

namespace I143
def B : Int := 625600
def P : Co := [92928, -217568, 236, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[218048, 928, 2],[425504, 4, 1],[418144, 924, 1],[],[],[]⟩
def Q0 : Co := [-31280]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[552000],[759456, -924, -1],[207456, -924, -1],[-218048, -928, -2],[-218048, -928, -2],[]⟩
def Q1 : Co := [78336, 68]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[544640, 920],[752096, -4, -1],[418144, 924, 1],[-7360, 920],[-425504, -4, -1],[-207456, 924, 1]⟩
def Q2 : Co := [-94112, -136]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[333952, -928, -2],[959552, -928, -2],[625600],[],[-418144, -924, -1],[-418144, -924, -1]⟩
def Q3 : Co := [78336, 68]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[552000],[1177600],[625600],[-333952, 928, 2],[-752096, 4, 1],[-207456, 924, 1]⟩
def Q4 : Co := [-31280]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [1074560, 3680]=true := by decide +kernel
def W0 : Co := [207456, -924, -1]
def W1 : Co := [210688, 1848, 2]
def W2 : Co := [326592, -8, -2]
def W3 : Co := [7360, -920]
def W5 : Co := [326592, -8, -2]
def W7 : Co := [7360, -920]
def W8 : Co := [210688, 1848, 2]
def W9 : Co := [207456, -924, -1]
def L0 : Six Co := ⟨W0,W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W7),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,[],W1,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,W7⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w7,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,0,w1,w2⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=1074560) (β:=3680) (by decide) affine (f2.hold z.2.2.1)
end I143

namespace I144
def B : Int := 56780
def P : Co := [50004, -153475, 4550, 125]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[19874, 555, 25],[38078, 2780, 50],[34068],[],[],[]⟩
def Q0 : Co := [-12036, -85]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[50100],[68304, 2225, 25],[18204, 2225, 25],[-19874, -555, -25],[-19874, -555, -25],[]⟩
def Q1 : Co := [-12716, -170]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[50100],[84168],[34068],[-4010, -2780, -50],[-38078, -2780, -50],[-18204, -2225, -25]⟩
def Q2 : Co := [24752, 255]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[25050],[81830],[56780],[],[-34068],[-34068]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[50100],[106880],[56780],[-25050],[-59118],[-34068]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [96860, 3340]=true := by decide +kernel
def W0 : Co := [18204, 2225, 25]
def W1 : Co := [15864, -2225, -25]
def W2 : Co := [30226, -555, -25]
def W3 : Co := [4010, 2780, 50]
def W5 : Co := [21040, -2780, -50]
def W8 : Co := [25050]
def W9 : Co := [22712]
def L0 : Six Co := ⟨W0,W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W1,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w1,w2⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,0,w9,0,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=96860) (β:=3340) (by decide) affine (f1.hold z.2.1)
end I144

end Quint05
