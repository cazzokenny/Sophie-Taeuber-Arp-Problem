import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I97
def B : Int := 1000
def P : Co := [-319, 582, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[600],[1100],[500],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[991, 1],[1991, 1],[1000],[-600],[-836, 4],[-236, 4]⟩
def Q1 : Co := [80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1764, 4],[2000],[1000],[-991, -1],[-1227, 3],[-236, 4]⟩
def Q2 : Co := [80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[600],[1600],[1000],[],[-500],[-500]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2000],[2000],[236, -4],[-600],[-600],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [2310, 10]=true := by decide +kernel
def W0 : Co := [264, 4]
def W2 : Co := [764, 4]
def W3 : Co := [600]
def W4 : Co := [500]
def W6 : Co := [236, -4]
def W7 : Co := [391, 1]
def W8 : Co := [773, 3]
def L0 : Six Co := ⟨(plus W0 W6),[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],[],(plus W0 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w6,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,0,w0+w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,w2,0,w8⟩ (support c)+
    dot ⟨w4,0,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,w7+w8,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h0 h2 h3 h4 h6 h7 h8
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2310) (β:=10) (by decide) affine (f1.hold z.2.1)
end I97

namespace I98
def B : Int := 1415476800000000
def P : Co := [-2699938857519, 14427163431594, -52353151185, -247760820, 336415, 1514, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[441168042186639, 20795652337215, -84936628050, -153621530, 525155, 571],[1615810491808821, 23040691356105, -31717577430, -163268550, 80865, 189],[1415476800000000],[],[],[]⟩
def Q0 : Co := [41555273966247960, -1551813620640, 237491518160, -1185086240, -1459240]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1191777334942275, 30460342299435, -191374729290, -134327490, 1413735, 1335],[1615810491808821, 23040691356105, -31717577430, -163268550, 80865, 189],[1174642449622182, 2245039018890, 53219050620, -9647020, -444290, -382],[-441168042186639, -20795652337215, 84936628050, 153621530, -525155, -571],[-441168042186639, -20795652337215, 84936628050, 153621530, -525155, -571],[]⟩
def Q1 : Co := [8014909169983680, -12414508965120, 1899932145280, -9480689920, -11673920]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2406920443133454, 7419650943330, -159657151860, 28941060, 1332870, 1146],[2830953600000000],[919754978433273, -3709825471665, 79828575930, -14470530, -666435, -573],[-696055513375548, -26750516827770, 111546153360, 148798020, -747300, -762],[-1615810491808821, -23040691356105, 31717577430, 163268550, -80865, -189],[-424033156866546, 7419650943330, -159657151860, 28941060, 1332870, 1146]⟩
def Q2 : Co := [-9634171171630140, -265809473675640, 1719426875760, -166604040, -2165940]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1911198621566727, 3709825471665, -79828575930, 14470530, 666435, 573],[2830953600000000],[1415476800000000],[-200333691808821, -23040691356105, 31717577430, 163268550, -80865, -189],[-1615810491808821, -23040691356105, 31717577430, 163268550, -80865, -189],[-919754978433273, 3709825471665, -79828575930, 14470530, 666435, 573]⟩
def Q3 : Co := [-9634171171630140, -265809473675640, 1719426875760, -166604040, -2165940]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2830953600000000],[2830953600000000],[424033156866546, -7419650943330, 159657151860, -28941060, -1332870, -1146],[-1191777334942275, -30460342299435, 191374729290, 134327490, -1413735, -1335],[-1191777334942275, -30460342299435, 191374729290, 134327490, -1413735, -1335],[]⟩
def Q4 : Co := [-30301840792971360, 545585269937040, -5576277414960, 10998984240, 17465040]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [3099894192000000, 14154768000000]=true := by decide +kernel
def W0 : Co := [1174642449622182, 2245039018890, 53219050620, -9647020, -444290, -382]
def W2 : Co := [495721821566727, 3709825471665, -79828575930, 14470530, 666435, 573]
def W3 : Co := [240834350377818, -2245039018890, -53219050620, 9647020, 444290, 382]
def W4 : Co := [254887471188909, 5954864490555, -26609525310, 4823510, 222145, 191]
def W5 : Co := [1215143108191179, -23040691356105, 31717577430, 163268550, -80865, -189]
def W7 : Co := [424033156866546, -7419650943330, 159657151860, -28941060, -1332870, -1146]
def W8 : Co := [1215143108191179, -23040691356105, 31717577430, 163268550, -80865, -189]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,(plus W2 W4),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W3 W4),W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,w2+w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,0,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=3099894192000000) (β:=14154768000000) (by decide) affine (f1.hold z.2.1)
end I98

namespace I99
def B : Int := 1279680000000000000000000000
def P : Co := [549860802713189311887936, -941188355051998179754944, 1745098900429205280240, -38220061882190880, 71351214940, 813316, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[381298634147364474798059520, 6083668352707952304921600, -134307641253597388800, 252915683699200, 2864953600, 3520],[1614693511201689867445396896, 795724022803792951237680, -17895048597450192240, 34372510931160, 383986530, 471],[1279680000000000000000000000],[],[],[]⟩
def Q0 : Co := [-160229310967870894332882944160, 3545737577931747686045760, -6693681225429723760, -75680255171440, -92964010]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1374688898405069602336190688, 2399968868411378853713040, -53685145792350576720, 103117532793480, 1151959590, 1413],[1614693511201689867445396896, 795724022803792951237680, -17895048597450192240, 34372510931160, 383986530, 471],[1233394877054325392647337376, -5287944329904159353683920, 116412592656147196560, -218543172768040, -2480967070, -3049],[-381298634147364474798059520, -6083668352707952304921600, 134307641253597388800, -252915683699200, -2864953600, -3520],[-621303246943984739907265728, -4479423507100366402446240, 98517544058697004320, -184170661836880, -2096980540, -2578],[-240004612796620265109206208, 1604244845607585902475360, -35790097194900384480, 68745021862320, 767973060, 942]⟩
def Q1 : Co := [77759237626971629581925991840, -1700668233522519870450240, 3144897674090272240, 36078818552560, 44394490]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2319355387203379734890793792, 1604244845607585902475360, -35790097194900384480, 68745021862320, 767973060, 942],[2559360000000000000000000000],[759842306398310132554603104, -802122422803792951237680, 17895048597450192240, -34372510931160, -383986530, -471],[-854851204803379734890793792, -1597846445607585902475360, 35790097194900384480, -68745021862320, -767973060, -942],[-1614693511201689867445396896, -795724022803792951237680, 17895048597450192240, -34372510931160, -383986530, -471],[-240004612796620265109206208, 1604244845607585902475360, -35790097194900384480, 68745021862320, 767973060, 942]⟩
def Q2 : Co := [-7311739963567405899982029120, 167552760609000568840320, -331022341775236320, -3625769530080, -4436820]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1799517693601689867445396896, 802122422803792951237680, -17895048597450192240, 34372510931160, 383986530, 471],[2559360000000000000000000000],[1279680000000000000000000000],[-335013511201689867445396896, -795724022803792951237680, 17895048597450192240, -34372510931160, -383986530, -471],[-1614693511201689867445396896, -795724022803792951237680, 17895048597450192240, -34372510931160, -383986530, -471],[-759842306398310132554603104, 802122422803792951237680, -17895048597450192240, 34372510931160, 383986530, 471]⟩
def Q3 : Co := [-7311739963567405899982029120, 167552760609000568840320, -331022341775236320, -3625769530080, -4436820]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2559360000000000000000000000],[2559360000000000000000000000],[240004612796620265109206208, -1604244845607585902475360, 35790097194900384480, -68745021862320, -767973060, -942],[-381298634147364474798059520, -6083668352707952304921600, 134307641253597388800, -252915683699200, -2864953600, -3520],[-381298634147364474798059520, -6083668352707952304921600, 134307641253597388800, -252915683699200, -2864953600, -3520],[]⟩
def Q4 : Co := [97093553268034076550921010560, -2180174865627228953276160, 4210828234889924160, 46852975679040, 57443160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [2929008364800000000000000000, 12796800000000000000000]=true := by decide +kernel
def W0 : Co := [993390264257705127538131168, -3683699484296573451208560, 80622495461246812080, -149798150905720, -1712994010, -2107]
def W2 : Co := [519837693601689867445396896, 802122422803792951237680, -17895048597450192240, 34372510931160, 383986530, 471]
def W3 : Co := [46285122945674607352662624, 5287944329904159353683920, -116412592656147196560, 218543172768040, 2480967070, 3049]
def W4 : Co := [473552570656015260092734272, -4485821907100366402446240, 98517544058697004320, -184170661836880, -2096980540, -2578]
def W5 : Co := [944666488798310132554603104, -795724022803792951237680, 17895048597450192240, -34372510931160, -383986530, -471]
def W6 : Co := [240004612796620265109206208, -1604244845607585902475360, 35790097194900384480, -68745021862320, -767973060, -942]
def W7 : Co := [993390264257705127538131168, -3683699484296573451208560, 80622495461246812080, -149798150905720, -1712994010, -2107]
def W8 : Co := [944666488798310132554603104, -795724022803792951237680, 17895048597450192240, -34372510931160, -383986530, -471]
def L0 : Six Co := ⟨(plus W0 W6),W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],W0,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W3 W4),W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w6,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0,0,w7⟩ (support b)+
    dot ⟨0,0,w5,0,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4,w5⟩ (support d)+
    dot ⟨0,0,w7+w8,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h7 h8
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2929008364800000000000000000) (β:=12796800000000000000000) (by decide) affine (f2.hold z.2.2.1)
end I99

namespace I100
def B : Int := 12026616398758080000000000000000
def P : Co := [135851343861596347620265921, -159899255873738507658530936, -80718416390408535792548, 22276517985017601592, 23204709477211270, 6152231472568, 754874332, 44296, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[4104429956214764990383729192262, -319990989867992707525298096518, -95553905025512214315543042, 64118341422546488481890, 33438023731556173970, 5587165337704686, 397053670826, 10213814],[13577946691591669646291792971743, -50805176218835276221721622927, -9238187905834956656959413, 10894681130521537616085, 4897668235290518205, 802229733114579, 57853763289, 1525671],[12026616398758080000000000000000],[],[],[]⟩
def Q0 : Co := [399170887155473438037356595823053590, 4446877636367804387567815116488420, 636677846745893573400123356650, -1011443494549332216399339400, -282475340518816975052150, -25504029245233306780, -754838287884490]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[10823954758882272000000000000000],[13577946691591669646291792971743, -50805176218835276221721622927, -9238187905834956656959413, 10894681130521537616085, 4897668235290518205, 802229733114579, 57853763289, 1525671],[9473516735376904655908063779481, 269185813649157431303576473591, 86315717119677257658583629, -53223660292024950865805, -28540355496265655765, -4784935604590107, -339199907537, -8688143],[-4104429956214764990383729192262, 319990989867992707525298096518, 95553905025512214315543042, -64118341422546488481890, -33438023731556173970, -5587165337704686, -397053670826, -10213814],[-4104429956214764990383729192262, 319990989867992707525298096518, 95553905025512214315543042, -64118341422546488481890, -33438023731556173970, -5587165337704686, -397053670826, -10213814],[]⟩
def Q1 : Co := [-340125706551396616057177796669749280, -4304560005941227929436794075256640, -654252744300414504707813576800, 979129716513323581188764800, 274621351004008466112800, 24769778656642221760, 731561567882080]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[20456688201463636212855867211100, -282112000255849830044150347900, -89395113088288909877570100, 56855220668865463404500, 30172911574695828500, 5052345515628300, 358484495300, 9196700],[24053232797516160000000000000000],[12026616398758080000000000000000],[-10823954758882272000000000000000],[-14420499354934795787144132788900, -282112000255849830044150347900, -89395113088288909877570100, 56855220668865463404500, 30172911574695828500, 5052345515628300, 358484495300, 9196700],[-3596544596052523787144132788900, -282112000255849830044150347900, -89395113088288909877570100, 56855220668865463404500, 30172911574695828500, 5052345515628300, 358484495300, 9196700]⟩
def Q2 : Co := [335621071125782119301713632240100000, -5039585478806979952497823596200000, -631172484445653657013406500000, 1135568507765353826434000000, 314735555799874161500000, 28472244465875800000, 845792908900000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10823954758882272000000000000000],[22850571157640352000000000000000],[12026616398758080000000000000000],[-1551330292833589646291792971743, 50805176218835276221721622927, 9238187905834956656959413, -10894681130521537616085, -4897668235290518205, -802229733114579, -57853763289, -1525671],[-13577946691591669646291792971743, 50805176218835276221721622927, 9238187905834956656959413, -10894681130521537616085, -4897668235290518205, -802229733114579, -57853763289, -1525671],[-2753991932709397646291792971743, 50805176218835276221721622927, 9238187905834956656959413, -10894681130521537616085, -4897668235290518205, -802229733114579, -57853763289, -1525671]⟩
def Q3 : Co := [-59045180604076821980178799153304310, -142317630426576458131021041231780, 17574897554520931307690220150, 32313778036008635210574600, 7853989514808508939350, 734250588591085020, 23276720002410]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[24053232797516160000000000000000],[24053232797516160000000000000000],[3596544596052523787144132788900, 282112000255849830044150347900, 89395113088288909877570100, -56855220668865463404500, -30172911574695828500, -5052345515628300, -358484495300, -9196700],[-10823954758882272000000000000000],[-10823954758882272000000000000000],[]⟩
def Q4 : Co := [-335621071125782119301713632240100000, 5039585478806979952497823596200000, 631172484445653657013406500000, -1135568507765353826434000000, -314735555799874161500000, -28472244465875800000, -845792908900000]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H1) (per H2)) [53362096961289600960000000000000, 12026616398758080000000000000]=true := by decide +kernel
def W0 : Co := [9473516735376904655908063779481, 269185813649157431303576473591, 86315717119677257658583629, -53223660292024950865805, -28540355496265655765, -4784935604590107, -339199907537, -8688143]
def W3 : Co := [2553099663381175344091936220519, -269185813649157431303576473591, -86315717119677257658583629, 53223660292024950865805, 28540355496265655765, 4784935604590107, 339199907537, 8688143]
def W4 : Co := [6719524802667507009616270807738, 319990989867992707525298096518, 95553905025512214315543042, -64118341422546488481890, -33438023731556173970, -5587165337704686, -397053670826, -10213814]
def W5 : Co := [8430071802705556212855867211100, -282112000255849830044150347900, -89395113088288909877570100, 56855220668865463404500, 30172911574695828500, 5052345515628300, 358484495300, 9196700]
def W7 : Co := [2753991932709397646291792971743, -50805176218835276221721622927, -9238187905834956656959413, 10894681130521537616085, 4897668235290518205, 802229733114579, 57853763289, 1525671]
def W8 : Co := [9632733442581364212855867211100, -282112000255849830044150347900, -89395113088288909877570100, 56855220668865463404500, 30172911574695828500, 5052345515628300, 358484495300, 9196700]
def W9 : Co := [842552663343126140852339817157, 332917176474685106265871970827, 98633300994123866534529513, -67749901799387001020585, -35070579809986346705, -5854575248742879, -416338258589, -10722371]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W5 W9),[],[],[],(plus W3 W4),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,(plus W7 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 0 d e)
    (w0 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w8⟩ (support c)+
    dot ⟨w5+w9,0,0,0,w3+w4,0⟩ (support d)+
    dot ⟨0,0,w8,w7+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=53362096961289600960000000000000) (β:=12026616398758080000000000000) (by decide) affine ((f1.hold z.2.1).add (f2.hold z.2.2.1))
end I100

end Pan04
