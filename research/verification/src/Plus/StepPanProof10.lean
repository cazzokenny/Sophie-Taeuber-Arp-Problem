import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I40
def B : Int := 7344412987257600000000
def P : Co := [423936000000, -5668480000000, 50348160000, 9472000, -601600, -240, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[3100394790036019200000, 63830275809968640000, -237643006886400000, -1854909992457600, -606485456640, 3304541064],[6744291549464371200000, 262495721964170240000, -704264053013120000, -5174476635177600, -1147153301440, 8884173784],[6744291549464371200000, 262495721964170240000, -704264053013120000, -5174476635177600, -1147153301440, 8884173784],[],[],[]⟩
def Q0 : Co := [-3697642229836068025679769600000, -74032277855064252210339840000, -258109469861923847321088000, -28784643705562839244800, 477962425342182802560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[9357300696305203200000, 1219617669155840000, -4332483823040000, -195126671097600, -336151534240, 514724704],[9357300696305203200000, 1219617669155840000, -4332483823040000, -195126671097600, -336151534240, 514724704],[3643896759428352000000, 198665446154201600000, -466621046126720000, -3319566642720000, -540667844800, 5579632720],[-3100394790036019200000, -63830275809968640000, 237643006886400000, 1854909992457600, 606485456640, -3304541064],[-3100394790036019200000, -63830275809968640000, 237643006886400000, 1854909992457600, 606485456640, -3304541064],[]⟩
def Q1 : Co := [-1018704663121702764410880000000, 105794422580481915502592000000, 353544400437002182707200000, -28765926292535598080000, -622646025801891968000]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[8987934570882662400000, -724555580645120000, 15987899222720000, -52793520103200, -167996376680, 176360303],[14688825974515200000000],[7344412987257600000000],[-5713403936876851200000, 197445828485045760000, -462288562303680000, -3124439971622400, -204516310560, 5064908016],[-9357300696305203200000, -1219617669155840000, 4332483823040000, 195126671097600, 336151534240, -514724704],[-369366125422540800000, -1944173249800960000, 20320383045760000, 142333150994400, 168155157560, -338364401]⟩
def Q2 : Co := [-2546282927441752731593779200000, 52703152633782093286577920000, 176414533463520998416384000, -14728229664305452009600, -310489137787047614080]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5713403936876851200000, -197445828485045760000, 462288562303680000, 3124439971622400, 204516310560, -5064908016],[13057816924134451200000, -197445828485045760000, 462288562303680000, 3124439971622400, 204516310560, -5064908016],[7344412987257600000000],[],[-6744291549464371200000, -262495721964170240000, 704264053013120000, 5174476635177600, 1147153301440, -8884173784],[-3643896759428352000000, -198665446154201600000, 466621046126720000, 3319566642720000, 540667844800, -5579632720]⟩
def Q3 : Co := [7274655575163394573729689600000, -84659356015658621043548160000, -272207130793579426739712000, 71933533144366236364800, 456006613360655149440]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[14688825974515200000000],[14688825974515200000000],[5700891403632537600000, 724555580645120000, -15987899222720000, 52793520103200, 167996376680, -176360303],[-8987934570882662400000, 724555580645120000, -15987899222720000, 52793520103200, 167996376680, -176360303],[-9357300696305203200000, -1219617669155840000, 4332483823040000, 195126671097600, 336151534240, -514724704],[]⟩
def Q4 : Co := [-12025754763871052045260800000, 194058656458864464718080000, 357666754980092937216000, 345266518037652969600, -833875113898369920]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [16157708571966720000000, 73444129872576000000]=true := by decide +kernel
def W0 : Co := [3643896759428352000000, 198665446154201600000, -466621046126720000, -3319566642720000, -540667844800, 5579632720]
def W2 : Co := [3274530634005811200000, 196721272904400640000, -446300663080960000, -3177233491725600, -372512687240, 5241268319]
def W3 : Co := [3100394790036019200000, 63830275809968640000, -237643006886400000, -1854909992457600, -606485456640, 3304541064]
def W4 : Co := [2613009146840832000000, -261276104295014400000, 699931569190080000, 4979349964080000, 811001767200, -8369449080]
def W5 : Co := [3700516227829248000000, -198665446154201600000, 466621046126720000, 3319566642720000, 540667844800, -5579632720]
def W7 : Co := [369366125422540800000, 1944173249800960000, -20320383045760000, -142333150994400, -168155157560, 338364401]
def W8 : Co := [5331525278209996800000, -1219617669155840000, 4332483823040000, 195126671097600, 336151534240, -514724704]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],[],W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W8,W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 0 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,w4,w0,0,0⟩ (support b)+
    dot ⟨w8,0,0,w5,w2,0⟩ (support c)+
    dot ⟨w5,0,0,0,w3,w4⟩ (support d)+
    dot ⟨0,0,0,w8,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 0 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=16157708571966720000000) (β:=73444129872576000000) (by decide) affine (f1.hold z.2.1)
end I40

namespace I41
def B : Int := 28000
def P : Co := [27425, -32790, 153]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[11380, 68],[31990, 14],[20610, -54],[],[],[]⟩
def Q0 : Co := [-480]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[33065, 109],[33065, 109],[20610, -54],[-11380, -68],[-11380, -68],[]⟩
def Q1 : Co := [-480]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[34140, 204],[54750, 150],[20610, -54],[-12455, -163],[-33065, -109],[]⟩
def Q2 : Co := [-480]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[34140, 204],[56000],[28000],[],[-20610, 54],[-20610, 54]⟩
def Q3 : Co := [-1280]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[56000],[56000],[21860, -204],[-34140, -204],[-34140, -204],[]⟩
def Q4 : Co := [2720]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [63980, 28]=true := by decide +kernel
def W0 : Co := [20610, -54]
def W2 : Co := [20610, -54]
def W3 : Co := [11380, 68]
def W4 : Co := [1075, 95]
def W5 : Co := [21685, 41]
def W8 : Co := [20610, -54]
def W9 : Co := [1250, -150]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus (plus W3 W4) W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],(plus W8 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,0,w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w4+w5⟩ (support d)+
    dot ⟨0,0,0,w8+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=63980) (β:=28) (by decide) affine (f2.hold z.2.2.1)
end I41

namespace I42
def B : Int := 3745905441563765808000000000
def P : Co := [98541765695871, -827088515105571, 24125092786659, -86158745895, -472634515, 830087, 3953, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1824351108370454918791313541, -8703122340335079740970618, 43509238260400696733235, 141779681215467564660, -798528230275562085, -2513282660105178, -1751410974771],[4132182970697900548999888395, -1158014369178580157026110, 113616665781653831600325, -35197055063752587300, -2674958487652482075, -6614312179790910, -4388389353045],[2307831862327445630208574854, 7545107971156499583944508, 70107427521253134867090, -176976736279220151960, -1876430257376919990, -4101029519685732, -2636978378274],[],[],[]⟩
def Q0 : Co := [152898179426215878108169251575979808680, 527585511657215169140986548022739400, 6175922478254910122306681317626000, 28286169084174155929412224294800, 51496700628193113864959958600, 30789552479619447390168360]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3792102766572010427900822070, 213510887553661510271012940, -1131101156118161861753550, -4078385795369724359800, 9254048756949621050, 33441805570552940, 22744546070430],[5233738122512912618737149708, 33819743150131828207889016, 140214855042506269734180, -353953472558440303920, -3752860514753839980, -8202059039371464, -5273956756548],[2307831862327445630208574854, 7545107971156499583944508, 70107427521253134867090, -176976736279220151960, -1876430257376919990, -4101029519685732, -2636978378274],[-1824351108370454918791313541, 8703122340335079740970618, -43509238260400696733235, -141779681215467564660, 798528230275562085, 2513282660105178, 1751410974771],[-1824351108370454918791313541, 8703122340335079740970618, -43509238260400696733235, -141779681215467564660, 798528230275562085, 2513282660105178, 1751410974771],[]⟩
def Q1 : Co := [-8818695854937679427966243122073418568440, 163175550493096800892586992023388093800, 239281870903310582263197316631314000, -1724560936994088577320779366212400, -4257439662659934409019762115800, -2578041338356020956386685880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[6050175527186629425163672362, 179691144403529682063123924, -1271316011160668131487730, -3724432322811284055880, 13006909271703461030, 41643864609924404, 28018502826978],[7491810883127531616000000000],[3745905441563765808000000000],[-2925906260185466988528574854, -26274635178975328623944508, -70107427521253134867090, 176976736279220151960, 1876430257376919990, 4101029519685732, 2636978378274],[-5233738122512912618737149708, -33819743150131828207889016, -140214855042506269734180, 353953472558440303920, 3752860514753839980, 8202059039371464, 5273956756548],[-1441635355940902190836327638, 179691144403529682063123924, -1271316011160668131487730, -3724432322811284055880, 13006909271703461030, 41643864609924404, 28018502826978]⟩
def Q2 : Co := [-8191566096014621266673654900249762631480, -16487517497489484392451286530321353400, 144669522512279389232629818937554000, 897315104852842316668581817597200, 1656632469741819975741392375400, 961943632059717161299616040]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2925906260185466988528574854, 26274635178975328623944508, 70107427521253134867090, -176976736279220151960, -1876430257376919990, -4101029519685732, -2636978378274],[6671811701749232796528574854, 26274635178975328623944508, 70107427521253134867090, -176976736279220151960, -1876430257376919990, -4101029519685732, -2636978378274],[3745905441563765808000000000],[],[-2307831862327445630208574854, -7545107971156499583944508, -70107427521253134867090, 176976736279220151960, 1876430257376919990, 4101029519685732, 2636978378274],[-2307831862327445630208574854, -7545107971156499583944508, -70107427521253134867090, 176976736279220151960, 1876430257376919990, 4101029519685732, 2636978378274]⟩
def Q3 : Co := [-380302713881145501961335446689348975920, -3779176722026256374412544323817431600, -19656917631703897181423949699468000, -55763376527639113428434704783200, -83107019879959047223907804400, -46357699783230500234793840]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[7491810883127531616000000000],[7491810883127531616000000000],[1441635355940902190836327638, -179691144403529682063123924, 1271316011160668131487730, 3724432322811284055880, -13006909271703461030, -41643864609924404, -28018502826978],[-3792102766572010427900822070, -213510887553661510271012940, 1131101156118161861753550, 4078385795369724359800, -9254048756949621050, -33441805570552940, -22744546070430],[-3792102766572010427900822070, -213510887553661510271012940, 1131101156118161861753550, 4078385795369724359800, -9254048756949621050, -33441805570552940, -22744546070430],[]⟩
def Q4 : Co := [17237666485407230318493064217436550367160, -143436441785238275294864147717272048200, -370470398262140984436709867187026000, 854723039584711218151220029103600, 2632417512169880366637317586200, 1631665853599914847931695320]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [8727959678843574332640000000, 37459054415637658080000000]=true := by decide +kernel
def W0 : Co := [2307831862327445630208574854, 7545107971156499583944508, 70107427521253134867090, -176976736279220151960, -1876430257376919990, -4101029519685732, -2636978378274]
def W2 : Co := [866196506386543439372247216, 187236252374686181647068432, -1201208583639414996620640, -3901409059090504207840, 11130479014326541040, 37542835090238672, 25381524448704]
def W3 : Co := [1824351108370454918791313541, -8703122340335079740970618, 43509238260400696733235, 141779681215467564660, -798528230275562085, -2513282660105178, -1751410974771]
def W4 : Co := [1101555151815012069737261313, 34977757519310408364915126, 26598189260852438133855, -318756417494687716620, -1077902027101357905, -1587746859580554, -885567403503]
def W5 : Co := [1438073579236320177791425146, -7545107971156499583944508, -70107427521253134867090, 176976736279220151960, 1876430257376919990, 4101029519685732, 2636978378274]
def W7 : Co := [1441635355940902190836327638, -179691144403529682063123924, 1271316011160668131487730, 3724432322811284055880, -13006909271703461030, -41643864609924404, -28018502826978]
def W8 : Co := [2258072760614618997262850292, -33819743150131828207889016, -140214855042506269734180, 353953472558440303920, 3752860514753839980, 8202059039371464, 5273956756548]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w7,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,w2,w8⟩ (support c)+
    dot ⟨w5,0,0,0,0,w3+w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=8727959678843574332640000000) (β:=37459054415637658080000000) (by decide) affine (f3.hold z.2.2.2.1)
end I42

namespace I43
def B : Int := 126960
def P : Co := [896, -1140, 18, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[66516, -2070, -69],[146740, -9062, -161],[80224, -6992, -92],[],[],[]⟩
def Q0 : Co := [11172480, 126960]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[173144, -7636, -184],[173144, -7636, -184],[80224, -6992, -92],[-66516, 2070, 69],[-66516, 2070, 69],[]⟩
def Q1 : Co := [11172480, 126960]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[157100, -2794, -64],[253920],[126960],[-92920, 644, 92],[-173144, 7636, 184],[-16044, 4842, 120]⟩
def Q2 : Co := [-5152000, 18400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[92920, -644, -92],[219880, -644, -92],[126960],[],[-80224, 6992, 92],[-80224, 6992, 92]⟩
def Q3 : Co := [-11003200, -169280]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[253920],[253920],[96820, 2794, 64],[-157100, 2794, 64],[-173144, 7636, 184],[]⟩
def Q4 : Co := [-6189760, -103040]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [279312, 12696]=true := by decide +kernel
def W0 : Co := [80224, -6992, -92]
def W2 : Co := [64180, -2150, 28]
def W3 : Co := [66516, -2070, -69]
def W4 : Co := [26404, 1426, -23]
def W5 : Co := [46736, 6992, 92]
def W7 : Co := [16044, -4842, -120]
def W8 : Co := [80776, 7636, 184]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],[],W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W8,W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 0 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,w4,w0,0,0⟩ (support b)+
    dot ⟨w8,0,0,w5,w2,0⟩ (support c)+
    dot ⟨w5,0,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,0,w8,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 0 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=279312) (β:=12696) (by decide) affine (f3.hold z.2.2.2.1)
end I43

end Pan04
