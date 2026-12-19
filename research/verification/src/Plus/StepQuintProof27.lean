import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I161
def B : Int := 56780
def P : Co := [50004, -153475, 4550, 125]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[25050],[47762],[22712],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[50100],[72812],[22712],[-25050],[-25050],[]⟩
def Q1 : Co := []
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[50100],[91016, 2225, 25],[40916, 2225, 25],[-19874, -555, -25],[-42586, -555, -25],[-22712]⟩
def Q2 : Co := [-12716, -170]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[19874, 555, 25],[60790, 2780, 50],[56780],[],[-22712],[-22712]⟩
def Q3 : Co := [-12036, -85]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[50100],[106880],[56780],[-4010, -2780, -50],[-60790, -2780, -50],[-40916, -2225, -25]⟩
def Q4 : Co := [24752, 255]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [96860, 3340]=true := by decide +kernel
def W0 : Co := [22712]
def W1 : Co := [5176, -555, -25]
def W2 : Co := [25050]
def W3 : Co := [19874, 555, 25]
def W5 : Co := [18204, 2225, 25]
def W8 : Co := [30226, -555, -25]
def W9 : Co := [15864, -2225, -25]
def L0 : Six Co := ⟨W0,[],(plus W1 W3),[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,[],(plus W1 W2)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,W9,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w1+w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,0,w1+w2⟩ (support c)+
    dot ⟨w5,w9,0,0,0,w3⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=96860) (β:=3340) (by decide) affine (f2.hold z.2.2.1)
end I161

namespace I163
def B : Int := 680
def P : Co := [-16, 16, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 3 := by decide +kernel
def H0 : Six Co := ⟨[420, 15],[624, -2],[204, -17],[],[],[]⟩
def Q0 : Co := [-8670]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[600],[1076, 17],[476, 17],[-420, -15],[-420, -15],[]⟩
def Q1 : Co := [-8670]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[180, -15],[860, -15],[680],[],[-204, 17],[-204, 17]⟩
def Q2 : Co := [-8670]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[420, 15],[896, 32],[476, 17],[-180, 15],[-384, 32],[-204, 17]⟩
def Q3 : Co := [34680]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[600],[1280],[680],[-180, 15],[-656, -2],[-476, -17]⟩
def Q4 : Co := [-8670]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1312, 4]=true := by decide +kernel
def W0 : Co := [204, -17]
def W1 : Co := [180, -15]
def W3 : Co := [240, 30]
def W4 : Co := [272, 34]
def W5 : Co := [272, 34]
def W7 : Co := [180, -15]
def W8 : Co := [204, -17]
def W9 : Co := [240, 30]
def L0 : Six Co := ⟨W0,[],(plus W1 W3),[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W5 W8),[],[],[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W9,W5,[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W8,[],(plus W7 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w1+w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w0+w4,0,0⟩ (support b)+
    dot ⟨w5+w8,0,0,0,0,w1⟩ (support c)+
    dot ⟨w4,0,w9,w5,0,w3⟩ (support d)+
    dot ⟨0,0,0,w8,0,w7+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h3 h4 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=1312) (β:=4) (by decide) affine (f1.hold z.2.1)
end I163

namespace I164
def B : Int := 35541539456754477159770040
def P : Co := [-1764674836433, 33564912564768, -1912651878093, -35432561864, 1349384349, 28677840, 130321]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[21216816171679913970316257, 1946439130065312888953086, 39507898782170225797706, -2191824053883143285070, -51254804780018667751, -248932022713144544],[31692759218435969913293688, 1569089650161827869632269, 30737741808198538196704, -1785231864122707754940, -41304151822182000344, -199991185525108621],[10475943046756055942977431, -377349479903485019320817, -8770156973971687601002, 406592189760435530130, 9950652957836667407, 48940837188035923],[],[],[]⟩
def Q0 : Co := [12555738001343452589827910272671935634, 201055068951394380412853539511130558, -22234417649513727105256855441699526, -601248317695536385915434912262154, -3178459451759454703201007536448]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[31360181873606891611561800],[53743163903121439325784984, -3438136918869823951317338, -22605262221257643393328, 4650031067829406218120, 89937963355594097048, 410774083027802122],[22382982029514547714223184, -3438136918869823951317338, -22605262221257643393328, 4650031067829406218120, 89937963355594097048, 410774083027802122],[-21216816171679913970316257, -1946439130065312888953086, -39507898782170225797706, 2191824053883143285070, 51254804780018667751, 248932022713144544],[-21216816171679913970316257, -1946439130065312888953086, -39507898782170225797706, 2191824053883143285070, 51254804780018667751, 248932022713144544],[]⟩
def Q1 : Co := [-79398250046947616883232775003435556576, 1140160871283175969877326278143954988, 261079886940016115083375196921108264, 5463349603470199719202419412588556, 26677695800772175317023703769472]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[8944947174972245001473599, -790978759770177323745968, 30284495283979588602822, 637135198162837173590, 2070068818486285343, -7709858819967078],[43599798201194461684539441, -1491697788804511062364252, 16902636560912582404378, 2458207013946262933050, 38683158575575429297, 161842060314657578],[35541539456754477159770040],[],[-10475943046756055942977431, 377349479903485019320817, 8770156973971687601002, -406592189760435530130, -9950652957836667407, -48940837188035923],[-10475943046756055942977431, 377349479903485019320817, 8770156973971687601002, -406592189760435530130, -9950652957836667407, -48940837188035923]⟩
def Q2 : Co := [-17330658532007226339443739028248708122, -704802995016261063242583356602877934, -49321163323410900656557737590159302, -822439140807352132925333658567078, -3651632428077267082662114367196]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[21216816171679913970316257, 1946439130065312888953086, 39507898782170225797706, -2191824053883143285070, -51254804780018667751, -248932022713144544],[43599798201194461684539441, -1491697788804511062364252, 16902636560912582404378, 2458207013946262933050, 38683158575575429297, 161842060314657578],[34654851026222216683065842, -700719029034333738618284, -13381858723067006198444, 1821071815783425759460, 36613089757089143954, 169551919134624656],[-8944947174972245001473599, 790978759770177323745968, -30284495283979588602822, -637135198162837173590, -2070068818486285343, 7709858819967078],[-19420890221728300944451030, 1168328239673662343066785, -21514338310007901001820, -1043727387923272703720, -12020721776322952750, -41230978368068845],[-10475943046756055942977431, 377349479903485019320817, 8770156973971687601002, -406592189760435530130, -9950652957836667407, -48940837188035923]⟩
def Q3 : Co := [28839266624058433273022923642047236312, -3005138287812882729636621123386041296, -198899547113205124027691340036481088, -3371189437302920050896305094623472, -15180949348243467997773287959624]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[31360181873606891611561800],[66901721330361368771331840],[35541539456754477159770040],[-8058258744439984524769401, 1491697788804511062364252, -16902636560912582404378, -2458207013946262933050, -38683158575575429297, -161842060314657578],[-43599798201194461684539441, 1491697788804511062364252, -16902636560912582404378, -2458207013946262933050, -38683158575575429297, -161842060314657578],[-22382982029514547714223184, 3438136918869823951317338, 22605262221257643393328, -4650031067829406218120, -89937963355594097048, -410774083027802122]⟩
def Q4 : Co := [55333903953552957359825680116965092752, 2368725342594573442589024662333833684, 9375241146113636706130736147231652, -668472707664391149465345747135852, -4666654572691985533387293906204]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [60629684955639990449019480, 2090678791573792774104120]=true := by decide +kernel
def W0 : Co := [10475943046756055942977431, -377349479903485019320817, -8770156973971687601002, 406592189760435530130, 9950652957836667407, 48940837188035923]
def W1 : Co := [8944947174972245001473599, -790978759770177323745968, 30284495283979588602822, 637135198162837173590, 2070068818486285343, -7709858819967078]
def W3 : Co := [12271868996707668968842658, 2737417889835490212699054, 9223403498190637194884, -2828959252045980458660, -53324873598504953094, -241222163893177466]
def W4 : Co := [11907038982758491771245753, -3060787438966338931996521, -13835105247285955792326, 4243438878068970687990, 79987310397757429641, 361833245839766199]
def W5 : Co := [24178907979466160740088411, -323369549130848719297467, -4611701749095318597442, 1414479626022990229330, 26662436799252476547, 120611081946588733]
def W7 : Co := [10143365701926977641245543, -1946439130065312888953086, -39507898782170225797706, 2191824053883143285070, 51254804780018667751, 248932022713144544]
def W8 : Co := [886688430532260476704198, 700719029034333738618284, 13381858723067006198444, -1821071815783425759460, -36613089757089143954, -169551919134624656]
def W9 : Co := [12271868996707668968842658, 2737417889835490212699054, 9223403498190637194884, -2828959252045980458660, -53324873598504953094, -241222163893177466]
def L0 : Six Co := ⟨W0,[],(plus W1 W3),[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,W8,[],[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],W5,[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W8 W9),W7⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w1+w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w0+w4,0,0⟩ (support b)+
    dot ⟨w5,w8,0,0,0,w1⟩ (support c)+
    dot ⟨w4,w9,0,w5,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w8+w9,w7⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h3 h4 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=60629684955639990449019480) (β:=2090678791573792774104120) (by decide) affine (f3.hold z.2.2.2.1)
end I164

namespace I165
def B : Int := 16995090998400
def P : Co := [5235200, -21695232, -568536, 1024, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[10988450697600, 151903018224, -207312192, -760266],[15643706919360, 18326020200, -11280840, -96705],[4655256221760, -133576998024, 196031352, 663561],[],[],[]⟩
def Q0 : Co := [1191761531900169120, -1296572304309408, -5717472495228]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[14995668528000],[27783599448960, 201888579984, -207312192, -760266],[12787930920960, 201888579984, -207312192, -760266],[-10988450697600, -151903018224, 207312192, 760266],[-10988450697600, -151903018224, 207312192, 760266],[]⟩
def Q1 : Co := [1776080178413340480, -1336570107545088, -6550716428568]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[4891786353920, -304255443904, 523793672, 1529196],[17679717274880, -102366863920, 316481480, 768930],[16995090998400],[],[-4655256221760, 133576998024, -196031352, -663561],[-4655256221760, 133576998024, -196031352, -663561]⟩
def Q2 : Co := [3527728400818643040, -4079430456314352, -14775459586452]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10988450697600, 151903018224, -207312192, -760266],[23776381618560, 353791598208, -414624384, -1520532],[12787930920960, 201888579984, -207312192, -760266],[-4891786353920, 304255443904, -523793672, -1529196],[-9547042575680, 437832441928, -719825024, -2192757],[-4655256221760, 133576998024, -196031352, -663561]⟩
def Q3 : Co := [-9016717816530893280, 9652943775226992, 36944375192172]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[14995668528000],[31990759526400],[16995090998400],[-684626276480, 102366863920, -316481480, -768930],[-17679717274880, 102366863920, -316481480, -768930],[-12787930920960, -201888579984, 207312192, 760266]⟩
def Q4 : Co := [2521147705398740640, -2940370907058144, -9900726681924]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [33590297502720, 99971123520]=true := by decide +kernel
def W0 : Co := [4655256221760, -133576998024, 196031352, 663561]
def W1 : Co := [4891786353920, -304255443904, 523793672, 1529196]
def W3 : Co := [6096664343680, 456158462128, -731105864, -2289462]
def W4 : Co := [8132674699200, 335465578008, -403343544, -1423827]
def W5 : Co := [8132674699200, 335465578008, -403343544, -1423827]
def W7 : Co := [4007217830400, -151903018224, 207312192, 760266]
def W8 : Co := [4207160077440, -201888579984, 207312192, 760266]
def W9 : Co := [6096664343680, 456158462128, -731105864, -2289462]
def L0 : Six Co := ⟨W0,[],(plus W1 W3),[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,W8,[],[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W9,W5,[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W8,(plus W7 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w1+w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w0+w4,0,0⟩ (support b)+
    dot ⟨w5,w8,0,0,0,w1⟩ (support c)+
    dot ⟨w4,0,w9,w5,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w8,w7+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h3 h4 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=33590297502720) (β:=99971123520) (by decide) affine (f1.hold z.2.1)
end I165

namespace I166
def B : Int := 46143016593297326611200000000000000000
def P : Co := [413340712309274571789041664, -2137850731015092351196397568, 412262405459905767075840, -30798069943247370240, 1111791541207360, -19370757488, 130321]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[27654783254751523651424666632413609984, 124512981042703022310448060962140160, -16704231737244335141274951920640, 807747862550057939101361280, -16669261532280687806280, 124415784250692387],[41235144200933015707448114116445700096, 96188179689994263029128181286359040, -12851034799601354888989536476160, 618689958167998231520232320, -12712038456568790837320, 94482147520672553],[13580360946181492056023447484032090112, -28324801352708759281319879675781120, 3853196937642980252285415444480, -189057904382059707581128960, 3957223075711896968960, -29933636730019834],[],[],[]⟩
def Q0 : Co := [-14423871659182527752610186243910503841179697152, 55220420669626875305805644407010165280700416, -4389830303723800248682991314150057390848, 114206326365267269901691050560967264, -971626784894111156969173757532]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[40714426405850582304000000000000000000],[69546581486487927212757505236383367168, -42158835329634681862542190449991680, 3394776844312072462745404446720, -48078215862514163156253440, -1372976480957216736560, 27141317438624374],[28832155080637344908757505236383367168, -42158835329634681862542190449991680, 3394776844312072462745404446720, -48078215862514163156253440, -1372976480957216736560, 27141317438624374],[-27654783254751523651424666632413609984, -124512981042703022310448060962140160, 16704231737244335141274951920640, -807747862550057939101361280, 16669261532280687806280, -124415784250692387],[-27654783254751523651424666632413609984, -124512981042703022310448060962140160, 16704231737244335141274951920640, -807747862550057939101361280, 16669261532280687806280, -124415784250692387],[]⟩
def Q1 : Co := [65835381424980067213288182143653091600262217728, -79152889034752055817106397233490422201626624, 2090543051675515852282720402960615414272, 31651930943826484789239859173895104, -880989878995688576230318480452]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[27362611635067971159476743533146406912, 260802434367465509167393690825850880, -37720080505462558324375330283520, 1945533318001721130208727040, -42625945696942386287040, 335840159400048816],[40942972581249463215500191017178497024, 232477633014756749886073811150069760, -33866883567819578072089914839040, 1756475413619661422627598080, -38668722621230489318080, 305906522670028982],[40942972581249463215500191017178497024, 232477633014756749886073811150069760, -33866883567819578072089914839040, 1756475413619661422627598080, -38668722621230489318080, 305906522670028982],[],[-13580360946181492056023447484032090112, 28324801352708759281319879675781120, -3853196937642980252285415444480, 189057904382059707581128960, -3957223075711896968960, 29933636730019834],[-13580360946181492056023447484032090112, 28324801352708759281319879675781120, -3853196937642980252285415444480, 189057904382059707581128960, -3957223075711896968960, 29933636730019834]⟩
def Q2 : Co := [-113599065422499085631137232794581041410787770368, -546354125709899827803494295155812029285728256, 51884520589539175500898208262586907578368, -1547917484165170654937613530384922624, 14712950447889851603421729683712]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[27654783254751523651424666632413609984, 124512981042703022310448060962140160, -16704231737244335141274951920640, 807747862550057939101361280, -16669261532280687806280, 124415784250692387],[56486938335388868560182171868796977152, 82354145713068340447905870512148480, -13309454892932262678529547473920, 759669646687543775945107840, -18042238013237904542840, 151557101689316761],[46143016593297326611200000000000000000],[],[-40942972581249463215500191017178497024, -232477633014756749886073811150069760, 33866883567819578072089914839040, -1756475413619661422627598080, 38668722621230489318080, -305906522670028982],[-13580360946181492056023447484032090112, 28324801352708759281319879675781120, -3853196937642980252285415444480, 189057904382059707581128960, -3957223075711896968960, 29933636730019834]⟩
def Q3 : Co := [48257688823367398075795564685585267796556136448, 501209110417067045058063086405940156921071616, -47258330400254836173194950486160863624448, 1429149922853732345068654083329772064, -13837417683983693150507249927432]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[40714426405850582304000000000000000000],[86857442999147908915200000000000000000],[46143016593297326611200000000000000000],[-10343921742091541948982171868796977152, -82354145713068340447905870512148480, 13309454892932262678529547473920, -759669646687543775945107840, 18042238013237904542840, -151557101689316761],[-56486938335388868560182171868796977152, -82354145713068340447905870512148480, 13309454892932262678529547473920, -759669646687543775945107840, 18042238013237904542840, -151557101689316761],[-28832155080637344908757505236383367168, 42158835329634681862542190449991680, -3394776844312072462745404446720, 48078215862514163156253440, 1372976480957216736560, -27141317438624374]⟩
def Q4 : Co := [13929866833334148094663672209253185855149113344, 69077483657957963256731961576352129285582848, -2326902937236054931302986865236601977344, -27090695997655444821971462679711808, 977083899983641280285012481704]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [75761404656006763551283200000000000000, 2714295093723372153600000000000000]=true := by decide +kernel
def W0 : Co := [13580360946181492056023447484032090112, -28324801352708759281319879675781120, 3853196937642980252285415444480, -189057904382059707581128960, 3957223075711896968960, -29933636730019834]
def W1 : Co := [27362611635067971159476743533146406912, 260802434367465509167393690825850880, -37720080505462558324375330283520, 1945533318001721130208727040, -42625945696942386287040, 335840159400048816]
def W3 : Co := [292171619683552491947923099267203072, -136289453324762486856945629863710720, 21015848768218223183100378362880, -1137785455451663191107365760, 25956684164661698480760, -211424375149356429]
def W4 : Co := [15251794134455852852734057752351277056, -13834033976925922581222310774210560, -458420093330907789540010997760, 140979688519545544424875520, -5330199556669113705520, 57074954168644208]
def W5 : Co := [27362611635067971159476743533146406912, 260802434367465509167393690825850880, -37720080505462558324375330283520, 1945533318001721130208727040, -42625945696942386287040, 335840159400048816]
def W7 : Co := [13059643151099058652575333367586390016, -124512981042703022310448060962140160, 16704231737244335141274951920640, -807747862550057939101361280, 16669261532280687806280, -124415784250692387]
def W9 : Co := [17310861512659981702442494763616632832, 42158835329634681862542190449991680, -3394776844312072462745404446720, 48078215862514163156253440, 1372976480957216736560, -27141317438624374]
def L0 : Six Co := ⟨W0,[],(plus W1 W3),[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],W5,W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W7⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 2 b e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w0,0,w1+w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w0+w4,0,0⟩ (support b)+
    dot ⟨0,w5,0,0,0,w1⟩ (support c)+
    dot ⟨w4,w9,0,0,w5,w3⟩ (support d)+
    dot ⟨0,0,0,0,w9,w7⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h3 h4 h5 h7 h9
      (val t W0) (val t W1) (val t W3) (val t W4) (val t W5) (val t W7) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=75761404656006763551283200000000000000) (β:=2714295093723372153600000000000000) (by decide) affine (f3.hold z.2.2.2.1)
end I166

end Quint05
