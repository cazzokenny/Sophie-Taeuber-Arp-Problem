import Plus.FivePrice
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e : Box}
open Mixed
namespace C41
def B : Int := 84000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-39520030982406696, 909148943268, 17080002, 51],[13110486175601472, 2994843577824, 56263536, 168],[84000000000000000],[84000000000000000],[84000000000000000],[44479969017593304, 909148943268, 17080002, 51]⟩
def Q0 : Co := [-2899196543960640, -25683577920, -55440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4165124117067648, -803437614784, 37509024, 112],[13110486175601472, 2994843577824, 56263536, 168],[52630517158008168, 2085694634556, 39183534, 117],[39520030982406696, -909148943268, -17080002, -51],[84000000000000000],[84000000000000000]⟩
def Q1 : Co := [511221763850560, 18419535680, 39760]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[84000000000000000],[13110486175601472, 2994843577824, 56263536, 168],[8945362058533824, 3798281192608, 18754512, 56],[-4165124117067648, 803437614784, -37509024, -112],[79834875882932352, 803437614784, -37509024, -112],[84000000000000000]⟩
def Q2 : Co := [-4991798240880640, -58112337920, -125440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[84000000000000000],[84000000000000000],[59722378456099632, -748710894456, -14065884, -42],[-24277621543900368, -748710894456, -14065884, -42],[-13110486175601472, -2994843577824, -56263536, -168],[70889513824398528, -2994843577824, -56263536, -168]⟩
def Q3 : Co := [3689886510495360, 32688190080, 70560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[24277621543900368, 748710894456, 14065884, 42],[84000000000000000],[84000000000000000],[70889513824398528, -2994843577824, -56263536, -168],[-13110486175601472, -2994843577824, -56263536, -168],[11167135368298896, -2246132683368, -42197652, -126]⟩
def Q4 : Co := [3689886510495360, 32688190080, 70560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [265725600000000000,8400000000000]=true := by decide +kernel
def W0 : Co := [97110486175601472, 2994843577824, 56263536, 168]
def W1 : Co := []
def W2 : Co := [92945362058533824, 3798281192608, 18754512, 56]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [59722378456099632, -748710894456, -14065884, -42]
def W6 : Co := [31369482841991832, -2085694634556, -39183534, -117]
def W7 : Co := [43685155099474344, -1712586558052, 20429022, 61]
def W8 : Co := [20112497426832720, 1552148509240, -23443140, -70]
def W9 : Co := [70889513824398528, -2994843577824, -56263536, -168]
def L0 : Six Co := ⟨(plus W0 W1),(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),W7,[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],(plus W5 W8),[],(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W4 W9),(plus W3 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],(plus (plus W6 W7) W8),[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨w2+w4,w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5+w8,0,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w4+w9,w3+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,w6+w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=8400000000000) (α:=265725600000000000) (by decide) affine f2 z.2.2.1
end C41
namespace C42
def B : Int := 10000
def P : Co := [516, -15492, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[-4500],[1000],[10000],[10000],[10000],[5500]⟩
def Q0 : Co := [0]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1000],[1000],[5500],[4500],[10000],[10000]⟩
def Q1 : Co := [0]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10000],[2254, 1],[],[-1000],[9000],[10000]⟩
def Q2 : Co := [-5]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10000],[10000],[7746, -1],[-2254, -1],[-2254, -1],[7746, -1]⟩
def Q3 : Co := [10]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2254, 1],[10000],[10000],[9000],[-1000],[]⟩
def Q4 : Co := [-5]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H4) [30254,1]=true := by decide +kernel
def W0 : Co := [11000]
def W1 : Co := []
def W2 : Co := [10000]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [7746, -1]
def W6 : Co := [4500]
def W7 : Co := [5500]
def W8 : Co := [1254, 1]
def W9 : Co := [7746, -1]
def L0 : Six Co := ⟨(plus W0 W1),(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),W7,[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W4 W9),(plus W3 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],(plus W6 W7),W8⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨w2+w4,w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w4+w9,w3+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,w6+w7,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=1) (α:=30254) (by decide) affine f4 z.2.2.2.2
end C42
namespace C43
def B : Int := 7027918262784000000000000000000
def P : Co := [298432886373491171045247, -354964906585231609991742, 106905656863755284505, -1419748773705540, -99539301695, -330782, 7]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-2515773579371369686966767092541, 1341124972715472830638935855, -13249970329320335327010, -820384355539838690, -1735581672305, 51294691],[-460901200830793513033232907459, -989729059576272830638935855, 13249970329320335327010, 820384355539838690, 1735581672305, -51294691],[6567017061953206486966767092541, -989729059576272830638935855, 13249970329320335327010, 820384355539838690, 1735581672305, -51294691],[7027918262784000000000000000000],[7027918262784000000000000000000],[4512144683412630313033232907459, 1341124972715472830638935855, -13249970329320335327010, -820384355539838690, -1735581672305, 51294691]⟩
def Q0 : Co := [-122303647425954372596562316010680230, 1326445277466182441980622846520, 66106151403051661800679820, 76740866404670261720, -3758779035407830]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1090238966261330774543581169160, 8034589424302966117578460200, -168067295443660548692400, -7162695326877575600, -11335960458200, 439096840],[3145111344801906948477115354242, 5703735392011220456300588490, -141567354785019878038380, -5521926615797898220, -7864797113590, 336507458],[2054872378540576173933534185082, -2330854032291745661277871710, 26499940658640670654020, 1640768711079677380, 3471163344610, -102589382],[2515773579371369686966767092541, -1341124972715472830638935855, 13249970329320335327010, 820384355539838690, 1735581672305, -51294691],[7027918262784000000000000000000],[7027918262784000000000000000000]⟩
def Q1 : Co := [-1570953354144285002484819400955750055, 29591546704038462726879456299820, 1046204607402991261740133870, 682695536372078873020, -58714222095106655]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[7027918262784000000000000000000],[2029539307261332693635895292290, 2008647356075741529394615050, -42016823860915137173100, -1790673831719393900, -2833990114550, 109774210],[939300341000001919092314123130, -6025942068227224588183845150, 126050471582745411519300, 5372021495158181700, 8501970343650, -329322630],[-1090238966261330774543581169160, -8034589424302966117578460200, 168067295443660548692400, 7162695326877575600, 11335960458200, -439096840],[5937679296522669225456418830840, -8034589424302966117578460200, 168067295443660548692400, 7162695326877575600, 11335960458200, -439096840],[7027918262784000000000000000000]⟩
def Q2 : Co := [1467337460356689196036470863768412000, -43428874420960636108790874288000, -1235692715384827487434808000, -301500815419517168000, 68859298177852000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[7027918262784000000000000000000],[7027918262784000000000000000000],[5937679296522669225456418830840, -8034589424302966117578460200, 168067295443660548692400, 7162695326877575600, 11335960458200, -439096840],[-1090238966261330774543581169160, -8034589424302966117578460200, 168067295443660548692400, 7162695326877575600, 11335960458200, -439096840],[-2029539307261332693635895292290, -2008647356075741529394615050, 42016823860915137173100, 1790673831719393900, 2833990114550, -109774210],[4998378955522667306364104707710, -2008647356075741529394615050, 42016823860915137173100, 1790673831719393900, 2833990114550, -109774210]⟩
def Q3 : Co := [1467337460356689196036470863768412000, -43428874420960636108790874288000, -1235692715384827487434808000, -301500815419517168000, 68859298177852000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1090238966261330774543581169160, 8034589424302966117578460200, -168067295443660548692400, -7162695326877575600, -11335960458200, 439096840],[7027918262784000000000000000000],[7027918262784000000000000000000],[7027918262784000000000000000000],[460901200830793513033232907459, 989729059576272830638935855, -13249970329320335327010, -820384355539838690, -1735581672305, 51294691],[-2054872378540576173933534185082, 2330854032291745661277871710, -26499940658640670654020, -1640768711079677380, -3471163344610, 102589382]⟩
def Q4 : Co := [-1241417919143139016991560010570393715, 55939756860416627048721669429660, 1359074671963612051328802310, -156434771937714798740, -75245595225189515]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H0) [22158323490731673600000000000000,702791826278400000000000000]=true := by decide +kernel
def W0 : Co := [6567017061953206486966767092541, -989729059576272830638935855, 13249970329320335327010, 820384355539838690, 1735581672305, -51294691]
def W1 : Co := []
def W2 : Co := [7967218603784001919092314123130, -6025942068227224588183845150, 126050471582745411519300, 5372021495158181700, 8501970343650, -329322630]
def W3 : Co := []
def W4 : Co := [1115572037540574254841220061952, 3695088035935478926905973440, -99550530924104740865280, -3731252784078504320, -5030806999040, 226733248]
def W5 : Co := [5937679296522669225456418830840, -8034589424302966117578460200, 168067295443660548692400, 7162695326877575600, 11335960458200, -439096840]
def W6 : Co := [4512144683412630313033232907459, 1341124972715472830638935855, -13249970329320335327010, -820384355539838690, -1735581672305, 51294691]
def W7 : Co := [3606012545632700461510348261701, 6693464451587493286939524345, -154817325114340213365390, -6342310971337736910, -9600378785895, 387802149]
def W8 : Co := []
def W9 : Co := [3882806917982093051522884645758, -5703735392011220456300588490, 141567354785019878038380, 5521926615797898220, 7864797113590, -336507458]
def L0 : Six Co := ⟨(plus W0 W1),(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),[],W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W4 W9),(plus W3 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],W6,(plus W7 W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨w2+w4,0,w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w4+w9,w3+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,w6,w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=702791826278400000000000000) (α:=22158323490731673600000000000000) (by decide) affine f0 z.1
end C43
namespace C44
def B : Int := 916591800000000000
def P : Co := [2916473586828089, -2981596950642788, 246770237886, -6273652, 49]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-254577296293791174, -494328850105794, 22445539662, -233142],[176567947811522287, -406567511749403, 17553563069, -182329],[431145244105313461, 87761338356391, -4891976593, 50813],[916591800000000000],[916591800000000000],[662014503706208826, -494328850105794, 22445539662, -233142]⟩
def Q0 : Co := [1617328770425585160, -201850798509360, 3128765640]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[143354619417790952, -289096173409288, 16114746424, -167384],[574499863523104413, -201334835052897, 11222769831, -116571],[431145244105313461, 87761338356391, -4891976593, 50813],[254577296293791174, 494328850105794, -22445539662, 233142],[916591800000000000],[916591800000000000]⟩
def Q1 : Co := [-622439219061690680, 313833292787280, -4864537720]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[916591800000000000],[264986604854447738, -72274043352322, 4028686606, -41846],[121631985436656786, 216822130056966, -12086059818, 125538],[-143354619417790952, 289096173409288, -16114746424, 167384],[773237180582209048, 289096173409288, -16114746424, 167384],[916591800000000000]⟩
def Q2 : Co := [-819320807005560160, -92220877640640, 1429459360]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[916591800000000000],[916591800000000000],[773237180582209048, 289096173409288, -16114746424, 167384],[-143354619417790952, 289096173409288, -16114746424, 167384],[-264986604854447738, 72274043352322, -4028686606, 41846],[651605195145552262, 72274043352322, -4028686606, 41846]⟩
def Q3 : Co := [-819320807005560160, -92220877640640, 1429459360]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[143354619417790952, -289096173409288, 16114746424, -167384],[916591800000000000],[916591800000000000],[916591800000000000],[485446555894686539, -87761338356391, 4891976593, -50813],[-431145244105313461, -87761338356391, 4891976593, -50813]⟩
def Q4 : Co := [643752062647225840, 72459261003360, -1123146640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [3236760623340000000,91659180000000]=true := by decide +kernel
def W0 : Co := [1093159747811522287, -406567511749403, 17553563069, -182329]
def W1 : Co := []
def W2 : Co := [1038223785436656786, 216822130056966, -12086059818, 125538]
def W3 : Co := []
def W4 : Co := [309513258668656675, -129060791700575, 7194083225, -74725]
def W5 : Co := [773237180582209048, 289096173409288, -16114746424, 167384]
def W6 : Co := [662014503706208826, -494328850105794, 22445539662, -233142]
def W7 : Co := [397931915711582126, 205232676696506, -6330793238, 65758]
def W8 : Co := []
def W9 : Co := [342091936476895587, 201334835052897, -11222769831, 116571]
def L0 : Six Co := ⟨(plus W0 W1),W3,W6,[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),[],W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W4 W9),(plus W3 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],[],(plus (plus W6 W7) W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3,w6,0,0,0⟩ (support a)+
    dot ⟨w2+w4,0,w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w4+w9,w3+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,0,w6+w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 0 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=91659180000000) (α:=3236760623340000000) (by decide) affine f1 z.2.1
end C44
namespace C45
def B : Int := 84000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-39520030982406696, 909148943268, 17080002, 51],[13110486175601472, 2994843577824, 56263536, 168],[84000000000000000],[84000000000000000],[84000000000000000],[44479969017593304, 909148943268, 17080002, 51]⟩
def Q0 : Co := [-2899196543960640, -25683577920, -55440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4165124117067648, -803437614784, 37509024, 112],[13110486175601472, 2994843577824, 56263536, 168],[52630517158008168, 2085694634556, 39183534, 117],[39520030982406696, -909148943268, -17080002, -51],[84000000000000000],[84000000000000000]⟩
def Q1 : Co := [511221763850560, 18419535680, 39760]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[84000000000000000],[13110486175601472, 2994843577824, 56263536, 168],[8945362058533824, 3798281192608, 18754512, 56],[-4165124117067648, 803437614784, -37509024, -112],[79834875882932352, 803437614784, -37509024, -112],[84000000000000000]⟩
def Q2 : Co := [-4991798240880640, -58112337920, -125440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[84000000000000000],[84000000000000000],[24277621543900368, 748710894456, 14065884, 42],[11167135368298896, -2246132683368, -42197652, -126],[-13110486175601472, -2994843577824, -56263536, -168],[70889513824398528, -2994843577824, -56263536, -168]⟩
def Q3 : Co := [3689886510495360, 32688190080, 70560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[59722378456099632, -748710894456, -14065884, -42],[84000000000000000],[84000000000000000],[70889513824398528, -2994843577824, -56263536, -168],[-13110486175601472, -2994843577824, -56263536, -168],[-24277621543900368, -748710894456, -14065884, -42]⟩
def Q4 : Co := [3689886510495360, 32688190080, 70560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [265725600000000000,8400000000000]=true := by decide +kernel
def W0 : Co := [97110486175601472, 2994843577824, 56263536, 168]
def W1 : Co := []
def W2 : Co := [92945362058533824, 3798281192608, 18754512, 56]
def W3 : Co := []
def W4 : Co := [15332259485366544, -3049570298152, -4688628, -14]
def W5 : Co := [79834875882932352, 803437614784, -37509024, -112]
def W6 : Co := [31369482841991832, -2085694634556, -39183534, -117]
def W7 : Co := [28352895614107800, 1336983740100, 25117650, 75]
def W8 : Co := []
def W9 : Co := [70889513824398528, -2994843577824, -56263536, -168]
def L0 : Six Co := ⟨(plus W0 W1),(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,[],(plus (plus W3 W4) W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W6 W7),(plus W8 W9)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,0,w3+w4+w5,0⟩ (support d)+
    dot ⟨0,0,0,0,w6+w7,w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=8400000000000) (α:=265725600000000000) (by decide) affine f2 z.2.2.1
end C45
end Five
