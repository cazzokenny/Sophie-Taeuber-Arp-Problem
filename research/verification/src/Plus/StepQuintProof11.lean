import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I69
def B : Int := 344504485489075456752000000000
def P : Co := [78789442725442275921, -137058793771179449448, -981599260178597652, -1159921779827256, 4377795417270, 13186635624, 13539468, 6072, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[158317671293166033696540460068, -19545178923349140855953564496, -104487916964267977852365252, 12823341060167076469320, 592788550084358682780, 869934794090794272, 466455696478596, 85583044712],[297706555371949487811768379752, -14324926261732435711433021544, -77676619923686829894076728, 8076345933949571607480, 439139536557633556920, 647081337514600008, 347697513553944, 63885400168],[139388884078783454115227919684, 5220252661616705144520542952, 26811297040581147958288524, -4746995126217504861840, -153649013526725125860, -222853456576194264, -118758182924652, -21697644544],[],[],[]⟩
def Q0 : Co := [484868982660215828125851007971433321248, 24447376041140243787012219671428658112, 85761217242313372927627220646025920, -165016829518334981347833466133760, -458898483294835554854382394080, -306315297067452972290532288, -63136316427243984945152]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[303974546019772461840000000000],[362647297809938669994186902325, -6296496560430643547930468025, -15643505647265187810668175, 24305123900723942104875, 113792133532747791375, 132709558910249925, 63910670539275, 11033548425],[204329626516772636297646442257, 13248682362918497308023096471, 88844411317002790041697077, 11481782840556865635555, -478996416551610891405, -737225235180544347, -402545025939321, -74549496287],[-158317671293166033696540460068, 19545178923349140855953564496, 104487916964267977852365252, -12823341060167076469320, -592788550084358682780, -869934794090794272, -466455696478596, -85583044712],[-158317671293166033696540460068, 19545178923349140855953564496, 104487916964267977852365252, -12823341060167076469320, -592788550084358682780, -869934794090794272, -466455696478596, -85583044712],[]⟩
def Q1 : Co := [-772467287998667998334354914389122900952, -16136392319524977693634284575127953688, -145593930118274036640848327114062080, 156511267407336032062949431380240, 610205465611904151760321042920, 435234368748354823080795912, 92410099498576315697648]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[303974546019772461840000000000],[575744161013545836467402760843, -20968512119004305456730387171, -109702418846689707122587977, 20925049027075057170945, 630719261261941279905, 914171313727544247, 487759253325021, 89260894187],[271769614993773374627402760843, -20968512119004305456730387171, -109702418846689707122587977, 20925049027075057170945, 630719261261941279905, 914171313727544247, 487759253325021, 89260894187],[-90877682816165295366784141482, -14672015558573661908799919146, -94058913199424519311919802, -3380074873648884933930, 516927127729193488530, 781461754817294322, 423848582785746, 78227345762],[-362647297809938669994186902325, 6296496560430643547930468025, 15643505647265187810668175, -24305123900723942104875, -113792133532747791375, -132709558910249925, -63910670539275, -11033548425],[-58672751790166208154186902325, 6296496560430643547930468025, 15643505647265187810668175, -24305123900723942104875, -113792133532747791375, -132709558910249925, -63910670539275, -11033548425]⟩
def Q2 : Co := [759931757593161858851319089451911397348, -27259066994246712209817482645136238488, -153245396148360501719638784570072580, 215931329193153321289668025704240, 714415622482356736962225507420, 495641600315038785238571112, 104031799624447489130948]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[158317671293166033696540460068, -19545178923349140855953564496, -104487916964267977852365252, 12823341060167076469320, 592788550084358682780, 869934794090794272, 466455696478596, 85583044712],[362647297809938669994186902325, -6296496560430643547930468025, -15643505647265187810668175, 24305123900723942104875, 113792133532747791375, 132709558910249925, 63910670539275, 11033548425],[344504485489075456752000000000],[],[-139388884078783454115227919684, -5220252661616705144520542952, -26811297040581147958288524, 4746995126217504861840, 153649013526725125860, 222853456576194264, 118758182924652, 21697644544],[-139388884078783454115227919684, -5220252661616705144520542952, -26811297040581147958288524, 4746995126217504861840, 153649013526725125860, 222853456576194264, 118758182924652, 21697644544]⟩
def Q3 : Co := [735676438973990063470832102825951534079, -5494127194277813909360784229811493174, 58568569764224789661387881163226785, -7658909053511672366985559708980, -173232702645210947072541583215, -140328155706086298724552374, -31343349315728270423121]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[303974546019772461840000000000],[648479031508847918592000000000],[344504485489075456752000000000],[-18142812320863213242186902325, 6296496560430643547930468025, 15643505647265187810668175, -24305123900723942104875, -113792133532747791375, -132709558910249925, -63910670539275, -11033548425],[-362647297809938669994186902325, 6296496560430643547930468025, 15643505647265187810668175, -24305123900723942104875, -113792133532747791375, -132709558910249925, -63910670539275, -11033548425],[-271769614993773374627402760843, 20968512119004305456730387171, 109702418846689707122587977, -20925049027075057170945, -630719261261941279905, -914171313727544247, -487759253325021, -89260894187]⟩
def Q4 : Co := [-1208009891228699752113647285860173351723, 24442210466909260025800331778647027238, 154509539260096375771472009874881955, -199766858028642699637798431241740, -692489902154214386795622573045, -484232516289854337304282362, -101962233380051549460323]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H2) (per H1)) [1193606717370973200158400000000, 2026496973465149745600000000]=true := by decide +kernel
def W0 : Co := [139388884078783454115227919684, 5220252661616705144520542952, 26811297040581147958288524, -4746995126217504861840, -153649013526725125860, -222853456576194264, -118758182924652, -21697644544]
def W2 : Co := [145656874726606428143459539932, 19545178923349140855953564496, 104487916964267977852365252, -12823341060167076469320, -592788550084358682780, -869934794090794272, -466455696478596, -85583044712]
def W3 : Co := [158317671293166033696540460068, -19545178923349140855953564496, -104487916964267977852365252, 12823341060167076469320, 592788550084358682780, 869934794090794272, 466455696478596, 85583044712]
def W4 : Co := [64940742437989182182418522573, 8028429701301792163502553519, 62033114276421642083408553, 16228777966774370497395, -325347403024885765545, -514371778604350083, -283786843014669, -52851851743]
def W5 : Co := [67439988477000738329756318586, -34217194481922802764753483642, -198546830163692497164285054, 9443266186518191535390, 1109715677813552171310, 1651396548908088594, 890304279264342, 163810390474]
def W8 : Co := [213096863203607166473215858518, -14672015558573661908799919146, -94058913199424519311919802, -3380074873648884933930, 516927127729193488530, 781461754817294322, 423848582785746, 78227345762]
def W9 : Co := [72734870495302082124597239157, 20968512119004305456730387171, 109702418846689707122587977, -20925049027075057170945, -630719261261941279905, -914171313727544247, -487759253325021, -89260894187]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,[],(plus W2 W5),[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,(plus W5 W9),[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,0,w2+w5,0⟩ (support c)+
    dot ⟨w4,w5+w9,0,0,0,w3⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=1193606717370973200158400000000) (β:=2026496973465149745600000000) (by decide) affine ((f2.hold z.2.2.1).add (f1.hold z.2.1))
end I69

namespace I70
def B : Int := 8079551501868000
def P : Co := [299163721, -315646948, 400734, 1868, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[4819023561292941, -20045601546201, -36515930913, -12458523],[4819023561292941, -20045601546201, -36515930913, -12458523],[4819023561292941, -20045601546201, -36515930913, -12458523],[],[],[]⟩
def Q0 : Co := [10415309030789102823537, 10538774174099136042, 2638651520805993]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[7129016031060000],[12701521258131926, 127448021514, 6000322482, 3385822],[5572505227071926, 127448021514, 6000322482, 3385822],[-5061701697873870, -98621050290, -1827593250, -1029630],[-5061701697873870, -98621050290, -1827593250, -1029630],[]⟩
def Q1 : Co := [30627754859498162520, -199032622232487120, -118528892799240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2531465286782894, 2478523482666, -24343953942, -8305682],[10611016788650894, 2478523482666, -24343953942, -8305682],[8079551501868000],[],[-4819023561292941, 20045601546201, 36515930913, 12458523],[-2287558274510047, 22524125028867, 12171976971, 4152841]⟩
def Q2 : Co := [-7021179622574602043944, -9367799265865898704, -2345468018494216]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5061701697873870, 98621050290, 1827593250, 1029630],[10634206924945796, 226069071804, 7827915732, 4415452],[5572505227071926, 127448021514, 6000322482, 3385822],[-2531465286782894, -2478523482666, 24343953942, 8305682],[-4819023561292941, 20045601546201, 36515930913, 12458523],[]⟩
def Q3 : Co := [-4154621855637101014089, 1738877360620412166, 781478459067999]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[7129016031060000],[15208567532928000],[8079551501868000],[-2531465286782894, -2478523482666, 24343953942, 8305682],[-8103970513854820, -2605971504180, 18343631460, 4919860],[-5572505227071926, -127448021514, -6000322482, -3385822]⟩
def Q4 : Co := [729864692563102071976, -2710819646621162384, -956133068580536]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [14115451741498800, 47526773540400]=true := by decide +kernel
def W1 : Co := [2531465286782894, 2478523482666, -24343953942, -8305682]
def W3 : Co := [2287558274510047, -22524125028867, -12171976971, -4152841]
def W4 : Co := [5572505227071926, 127448021514, 6000322482, 3385822]
def W5 : Co := [3284946952561879, 22651573050381, 18172299453, 7538663]
def W7 : Co := [2067314333186130, -98621050290, -1827593250, -1029630]
def W8 : Co := [2507046274796074, -127448021514, -6000322482, -3385822]
def W9 : Co := [2530236411090976, -2379902432376, 26171547192, 9335312]
def L0 : Six Co := ⟨[],(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,W4,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W5 W8),[],[],[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W9,W5,W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W8,[],(plus W7 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 2 d e)
    (w1 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w4,0,0⟩ (support b)+
    dot ⟨w5+w8,0,0,0,w1,0⟩ (support c)+
    dot ⟨w4,0,w9,w5,w3,0⟩ (support d)+
    dot ⟨0,0,0,w8,0,w7+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h7 : R 2 b e) (h8 : R 0 c e) (h9 : R 2 d e) : False := by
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
    exact pay h1 h3 h4 h5 h7 h8 h9
      (val t W1) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=14115451741498800) (β:=47526773540400) (by decide) affine (f2.hold z.2.2.1)
end I70

namespace I71
def B : Int := 587201760000
def P : Co := [119827146241, -125911556324, 40393926, 16156, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[349113522903, -276939009, -63891, -3],[349113522903, -276939009, -63891, -3],[349113522903, -276939009, -63891, -3],[],[],[]⟩
def Q0 : Co := [26111280033, 4045014, 153]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[345462059002, -69488406, -42594, -2],[697783115002, -69488406, -42594, -2],[352321056000],[],[-349113522903, 276939009, 63891, 3],[-3651463901, 207450603, 21297, 1]⟩
def Q1 : Co := [-19295348296, -3595568, -136]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[518119200000],[870440256000],[352321056000],[-345462059002, 69488406, 42594, 2],[-349113522903, 276939009, 63891, 3],[]⟩
def Q2 : Co := [-6815931737, -449446, -17]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[376499952000],[728821008000],[587201760000],[],[-352321056000],[-352321056000]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[518119200000],[1105320960000],[587201760000],[-141619248000],[-728821008000],[-352321056000]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1042801243200, 345412800]=true := by decide +kernel
def W0 : Co := [345462059002, -69488406, -42594, -2]
def W1 : Co := [3651463901, -207450603, -21297, -1]
def W2 : Co := [348669592099, 207450603, 21297, 1]
def W4 : Co := [345462059002, -69488406, -42594, -2]
def W5 : Co := [31037892998, 69488406, 42594, 2]
def W8 : Co := [141619248000]
def W9 : Co := [234880704000]
def L0 : Six Co := ⟨[],(plus W0 W1),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,[],W0,[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W2,W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],[],(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w0+w1,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,0,w0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w2,w1,0⟩ (support c)+
    dot ⟨0,w9,0,0,0,w4+w5⟩ (support d)+
    dot ⟨0,0,0,0,w9,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h2 h4 h5 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=1042801243200) (β:=345412800) (by decide) affine (f1.hold z.2.1)
end I71

namespace I72
def B : Int := 238060502247774178667520000000
def P : Co := [48246326003290736881, -56727383619718287224, -504956204711621108, -126399164618792, 5882267422870, 14602018552, 14207212, 6184, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[196367052882199447963547154105, 4311618469698843710134649145, 5829130390633424119617645, -52675340580606462473475, -154173317390153582325, -160191018350564565, -72472642751985, -12031930785],[196367052882199447963547154105, 4311618469698843710134649145, 5829130390633424119617645, -52675340580606462473475, -154173317390153582325, -160191018350564565, -72472642751985, -12031930785],[56995331462359514665235098353, 1875153760571711955638872677, 5039031761065367571340797, -30215916867909905761935, -106658382945278494845, -121280852135715009, -58227729341361, -10088556501],[],[],[]⟩
def Q0 : Co := [-305361905440889606760972083010481435503, -1688706548007711342687321890744969766, 6147137940721515642673142162712495, 24911252747604348097830620896620, 28887627421972580726611658655, 13884223623344920825608474, 2396841131724409460673]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[146970235236876058328939810955, 5031195373253120085052510495, 3259874512824568953667295, -54990819714696415343725, -130582663204843006575, -118247283141604115, -47899069935035, -7249600735],[335738774302039381261859209857, 6748083178825975464630425613, 6619229020201480667894493, -75134764293303019185015, -201688251835028669805, -199101184565414121, -86717556162609, -13975305069],[188768539065163322932919398902, 1716887805572855379577915118, 3359354507376911714227198, -20143944578606603841290, -71105588630185663230, -80853901423810006, -38818486227574, -6725704334],[-7598513817036125030627755203, -2594730664125988330556734027, -2469775883256512405390447, 32531396001999858632185, 83067728759967919095, 79337116926754559, 33654156524411, 5306226451],[-196367052882199447963547154105, -4311618469698843710134649145, -5829130390633424119617645, 52675340580606462473475, 154173317390153582325, 160191018350564565, 72472642751985, 12031930785],[-49396817645323389634607343150, 719576903554276374917861350, -2569255877808855165950350, -2315479134089952870250, 23590654185310575750, 41943735208960450, 24573572816950, 4782330050]⟩
def Q1 : Co := [-203553571024333537035877514655192411072, -31835941450681613179781644680648384, 1461421200528951546008388246356880, 2536267412608318568613842354880, 1743137836360367386620690720, 544191448728855045269376, 64203961331112715152]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[210053384336271334118400000000],[398821923401434657051319398902, 1716887805572855379577915118, 3359354507376911714227198, -20143944578606603841290, -71105588630185663230, -80853901423810006, -38818486227574, -6725704334],[188768539065163322932919398902, 1716887805572855379577915118, 3359354507376911714227198, -20143944578606603841290, -71105588630185663230, -80853901423810006, -38818486227574, -6725704334],[-146970235236876058328939810955, -5031195373253120085052510495, -3259874512824568953667295, 54990819714696415343725, 130582663204843006575, 118247283141604115, 47899069935035, 7249600735],[-196367052882199447963547154105, -4311618469698843710134649145, -5829130390633424119617645, 52675340580606462473475, 154173317390153582325, 160191018350564565, 72472642751985, 12031930785],[]⟩
def Q2 : Co := [484146315318469076009525756849129060760, 1335585518207893560670596805528535520, -6001043625154291263254457507127000, -21948065672748764454835007659200, -24848870786419981238144743000, -11860991036267994352901280, -2046596388848669949160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[139371721419839933298312055752, 2436464709127131754495776468, 790098629568056548276848, -22459423712696556711540, -47514934444875087480, -38910166214849556, -14244913410624, -1943374284],[196367052882199447963547154105, 4311618469698843710134649145, 5829130390633424119617645, -52675340580606462473475, -154173317390153582325, -160191018350564565, -72472642751985, -12031930785],[196367052882199447963547154105, 4311618469698843710134649145, 5829130390633424119617645, -52675340580606462473475, -154173317390153582325, -160191018350564565, -72472642751985, -12031930785],[],[-56995331462359514665235098353, -1875153760571711955638872677, -5039031761065367571340797, 30215916867909905761935, 106658382945278494845, 121280852135715009, 58227729341361, 10088556501],[-56995331462359514665235098353, -1875153760571711955638872677, -5039031761065367571340797, 30215916867909905761935, 106658382945278494845, 121280852135715009, 58227729341361, 10088556501]⟩
def Q3 : Co := [-203553571024333537035877514655192411072, -31835941450681613179781644680648384, 1461421200528951546008388246356880, 2536267412608318568613842354880, 1743137836360367386620690720, 544191448728855045269376, 64203961331112715152]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[210053384336271334118400000000],[448113886584045512785920000000],[238060502247774178667520000000],[],[-196367052882199447963547154105, -4311618469698843710134649145, -5829130390633424119617645, 52675340580606462473475, 154173317390153582325, 160191018350564565, 72472642751985, 12031930785],[-188768539065163322932919398902, -1716887805572855379577915118, -3359354507376911714227198, 20143944578606603841290, 71105588630185663230, 80853901423810006, 38818486227574, 6725704334]⟩
def Q4 : Co := [228322732171087604823201355471737196887, 416792912701181008376288374577731014, -3068936716625127471435461148299255, -8035721900072220780223297947180, -7525032308273334261708297095, -3111615484534636563245946, -478652665537964941817]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H3) (per H2)) [872421722943313607705088000000, 1400355895575142227456000000]=true := by decide +kernel
def W0 : Co := [7598513817036125030627755203, 2594730664125988330556734027, 2469775883256512405390447, -32531396001999858632185, -83067728759967919095, -79337116926754559, -33654156524411, -5306226451]
def W1 : Co := [49396817645323389634607343150, -719576903554276374917861350, 2569255877808855165950350, 2315479134089952870250, -23590654185310575750, -41943735208960450, -24573572816950, -4782330050]
def W2 : Co := [139371721419839933298312055752, 2436464709127131754495776468, 790098629568056548276848, -22459423712696556711540, -47514934444875087480, -38910166214849556, -14244913410624, -1943374284]
def W3 : Co := [139371721419839933298312055752, 2436464709127131754495776468, 790098629568056548276848, -22459423712696556711540, -47514934444875087480, -38910166214849556, -14244913410624, -1943374284]
def W4 : Co := [131773207602803808267684300549, -158265954998856576060957559, -1679677253688455857113599, 10071972289303301920645, 35552794315092831615, 40426950711905003, 19409243113787, 3362852167]
def W7 : Co := [139371721419839933298312055752, 2436464709127131754495776468, 790098629568056548276848, -22459423712696556711540, -47514934444875087480, -38910166214849556, -14244913410624, -1943374284]
def W8 : Co := [63083149099395275789460189045, -5031195373253120085052510495, -3259874512824568953667295, 54990819714696415343725, 130582663204843006575, 118247283141604115, 47899069935035, 7249600735]
def W9 : Co := [7598513817036125030627755203, 2594730664125988330556734027, 2469775883256512405390447, -32531396001999858632185, -83067728759967919095, -79337116926754559, -33654156524411, -5306226451]
def L0 : Six Co := ⟨[],(plus W0 W1),W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W7,[],(plus W0 W4),[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],(plus W4 W9),[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,(plus W7 W8)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w0+w1,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,w7,0,w0+w4,0⟩ (support b)+
    dot ⟨0,0,w8,w2,w1,0⟩ (support c)+
    dot ⟨0,w4+w9,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w9,w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=872421722943313607705088000000) (β:=1400355895575142227456000000) (by decide) affine ((f3.hold z.2.2.2.1).add (f2.hold z.2.2.1))
end I72

namespace I73
def B : Int := 340
def P : Co := [4, -404, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[202, -1],[202, -1],[202, -1],[],[],[]⟩
def Q0 : Co := [17]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[300],[302, 1],[204],[],[-202, 1],[]⟩
def Q1 : Co := [-34]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[300],[504],[204],[-98, -1],[-302, -1],[-2, -1]⟩
def Q2 : Co := [17]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[218],[422],[340],[],[-204],[-204]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[300],[640],[340],[-82],[-422],[-204]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [604, 2]=true := by decide +kernel
def W0 : Co := [202, -1]
def W2 : Co := [202, -1]
def W4 : Co := [98, 1]
def W5 : Co := [120, -1]
def W8 : Co := [82]
def W9 : Co := [136]
def L0 : Six Co := ⟨[],W0,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,[],W0,[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],[],(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w0,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,0,w0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w2,0⟩ (support c)+
    dot ⟨0,w9,0,0,0,w4+w5⟩ (support d)+
    dot ⟨0,0,0,0,w9,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h2 h4 h5 h8 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=604) (β:=2) (by decide) affine (f1.hold z.2.1)
end I73

end Quint05
