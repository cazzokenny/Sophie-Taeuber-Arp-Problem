import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I28
def B : Int := 259200000000000000000
def P : Co := [6029607290680169795041, -8773848536338681231206, 1918883497994654415, -162432106526420, 6639439215, -131046, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[202467811522067416804, -2462478787857763220, 373250025748840, -20306275240, 472820, -4],[202467811522067416804, -2462478787857763220, 373250025748840, -20306275240, 472820, -4],[202467811522067416804, -2462478787857763220, 373250025748840, -20306275240, 472820, -4],[],[],[]⟩
def Q0 : Co := [1131799584344793760, -6835552204685440, 588574349760, -16858240, 160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[438481904678482826392, 3671425929398486440, -602129510337680, 35370710480, -885640, 8],[518400000000000000000],[259200000000000000000],[-239027749050137560799, -308716785385180805, 57219871147210, -3766108810, 103205, -1],[-318945844371654734407, 3362709144013305635, -544909639190470, 31604601670, -782435, 7],[-79918095321517173608, 3671425929398486440, -602129510337680, 35370710480, -885640, 8]⟩
def Q1 : Co := [-1551914520891618720, -12867577556056320, 1336585049280, -44574720, 480]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[218855498100275121598, 617433570770361610, -114439742294420, 7532217620, -206410, 2],[298773593421792295206, -3053992358628124830, 487689768043260, -27838492860, 679230, -6],[259200000000000000000],[],[-202467811522067416804, 2462478787857763220, -373250025748840, 20306275240, -472820, 4],[]⟩
def Q2 : Co := [14412493357631200, 22269744930627200, -2263450948800, 74691200, -800]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[239027749050137560799, 308716785385180805, -57219871147210, 3766108810, -103205, 1],[498227749050137560799, 308716785385180805, -57219871147210, 3766108810, -103205, 1],[259200000000000000000],[-39573593421792295206, 3053992358628124830, -487689768043260, 27838492860, -679230, 6],[-298773593421792295206, 3053992358628124830, -487689768043260, 27838492860, -679230, 6],[-79918095321517173608, 3671425929398486440, -602129510337680, 35370710480, -885640, 8]⟩
def Q3 : Co := [-1551914520891618720, -12867577556056320, 1336585049280, -44574720, 480]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[518400000000000000000],[518400000000000000000],[79918095321517173608, -3671425929398486440, 602129510337680, -35370710480, 885640, -8],[-218855498100275121598, -617433570770361610, 114439742294420, -7532217620, 206410, -2],[-218855498100275121598, -617433570770361610, 114439742294420, -7532217620, 206410, -2],[]⟩
def Q4 : Co := [1957616964080812480, 10300962386170880, -998293499520, 31316480, -320]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [574361280000000000000, 25920000000000000]=true := by decide +kernel
def W1 : Co := [202467811522067416804, -2462478787857763220, 373250025748840, -20306275240, 472820, -4]
def W4 : Co := [179281904678482826392, 3671425929398486440, -602129510337680, 35370710480, -885640, 8]
def W5 : Co := [179281904678482826392, 3671425929398486440, -602129510337680, 35370710480, -885640, 8]
def W7 : Co := [199454155628345265593, 3362709144013305635, -544909639190470, 31604601670, -782435, 7]
def W8 : Co := [79918095321517173608, -3671425929398486440, 602129510337680, -35370710480, 885640, -8]
def W9 : Co := [20172250949862439201, -308716785385180805, 57219871147210, -3766108810, 103205, -1]
def L0 : Six Co := ⟨[],W1,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,W5,[],[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W9),W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w1 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w1,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w4,0,w7⟩ (support b)+
    dot ⟨w8,w5,0,0,w1,0⟩ (support c)+
    dot ⟨w4,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w7+w9,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 5 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h4 h5 h7 h8 h9
      (val t W1) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=574361280000000000000) (β:=25920000000000000) (by decide) affine (f2.hold z.2.2.1)
end I28

namespace I29
def B : Int := 1478369648793600000000000000000000000
def P : Co := [246065095583312640153642644942241, -1377204564883836520815160270089816, -58347947937257312022112460868, 2901758123202760262347992, 237227386167497554470, 6076341209109528, 74158602492, 437736, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1144847316268309569897493361608498143, 1639283029490650386183300340021053, 36510418786605021181113737427, -4212342057418038415410615, -215737028643920912595, -3925444168990521, -30867635871, -87309],[1144847316268309569897493361608498143, 1639283029490650386183300340021053, 36510418786605021181113737427, -4212342057418038415410615, -215737028643920912595, -3925444168990521, -30867635871, -87309],[1144847316268309569897493361608498143, 1639283029490650386183300340021053, 36510418786605021181113737427, -4212342057418038415410615, -215737028643920912595, -3925444168990521, -30867635871, -87309],[],[],[]⟩
def Q0 : Co := [-27257564350056223870854171056343709110, -18964543387140824416659226238896980, -53084601157403052741004349850, 51782486602371910070610600, 1741846072398912271350, 20532439472752620, 76228614810]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2490684322759301076945385466394664317, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329],[2956739297587200000000000000000000000],[1478369648793600000000000000000000000],[-1330532683914240000000000000000000000],[-1796587658742138923054614533605335683, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329],[-466054974827898923054614533605335683, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329]⟩
def Q1 : Co := [518154182552710025241582054499867915290, -6911437200887595414893702548077057780, -6045898637571635859024271055850, 17743050367917020491581786600, 454667077328222987917350, 4036339141324127820, 11975559602410]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1330532683914240000000000000000000000],[2299478307768459009652943441344334445, 31970215129622043038967455868157095, 691387085155215028380949380105, -81551587385988872442580725, -3819528389142294748425, -62580904280445915, -444512757165, -1152535],[968945623854219009652943441344334445, 31970215129622043038967455868157095, 691387085155215028380949380105, -81551587385988872442580725, -3819528389142294748425, -62580904280445915, -444512757165, -1152535],[-175901692414090560244549920264163698, 30330932100131392652784155528136042, 654876666368610007199835642678, -77339245328570834027170110, -3603791360498373835830, -58655460111455394, -413645121294, -1065226],[-1144847316268309569897493361608498143, -1639283029490650386183300340021053, -36510418786605021181113737427, 4212342057418038415410615, 215737028643920912595, 3925444168990521, 30867635871, 87309],[]⟩
def Q2 : Co := [-514189965856805284395014566160518764450, -6649730931869427948199121216941775100, -5628407999619816620634990300750, 17061128126698158394618347000, 434114628184379873393250, 3824959776902856900, 11270835695950]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1330532683914240000000000000000000000],[2808902332707840000000000000000000000],[1478369648793600000000000000000000000],[],[-1144847316268309569897493361608498143, -1639283029490650386183300340021053, -36510418786605021181113737427, 4212342057418038415410615, 215737028643920912595, 3925444168990521, 30867635871, 87309],[-968945623854219009652943441344334445, -31970215129622043038967455868157095, -691387085155215028380949380105, 81551587385988872442580725, 3819528389142294748425, 62580904280445915, 444512757165, 1152535]⟩
def Q3 : Co := [541447530206861508265868737216862473560, 6668695475256568772615780443180672080, 5681492600777219673375994650600, -17112910613300530304688957600, -435856474256778785664600, -3845492216375609520, -11347064310760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2956739297587200000000000000000000000],[2956739297587200000000000000000000000],[466054974827898923054614533605335683, 30828080788335156114845255641476393, 667046805964145014260206888487, -78743359347710180165640315, -3675703703379680806695, -59963941501118901, -423934333251, -1094329],[-1330532683914240000000000000000000000],[-1330532683914240000000000000000000000],[]⟩
def Q4 : Co := [-518154182552710025241582054499867915290, 6911437200887595414893702548077057780, 6045898637571635859024271055850, -17743050367917020491581786600, -454667077328222987917350, -4036339141324127820, -11975559602410]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H2) (per H1)) [6610825558510341120000000000000000000, 147836964879360000000000000000000]=true := by decide +kernel
def W1 : Co := [968945623854219009652943441344334445, 31970215129622043038967455868157095, 691387085155215028380949380105, -81551587385988872442580725, -3819528389142294748425, -62580904280445915, -444512757165, -1152535]
def W2 : Co := [502890649026320086598328907738998762, 1142134341286886924122200226680702, 24340279191070014120742491618, -2808228038278692276940410, -143824685762613941730, -2616962779327014, -20578423914, -58206]
def W3 : Co := [175901692414090560244549920264163698, -30330932100131392652784155528136042, -654876666368610007199835642678, 77339245328570834027170110, 3603791360498373835830, 58655460111455394, 413645121294, 1065226]
def W4 : Co := [509424024939380990347056558655665555, -31970215129622043038967455868157095, -691387085155215028380949380105, 81551587385988872442580725, 3819528389142294748425, 62580904280445915, 444512757165, 1152535]
def W5 : Co := [1154630991500149439755450079735836302, 30330932100131392652784155528136042, 654876666368610007199835642678, -77339245328570834027170110, -3603791360498373835830, -58655460111455394, -413645121294, -1065226]
def W7 : Co := [1160151638845061076945385466394664317, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329]
def W8 : Co := [466054974827898923054614533605335683, 30828080788335156114845255641476393, 667046805964145014260206888487, -78743359347710180165640315, -3675703703379680806695, -59963941501118901, -423934333251, -1094329]
def L0 : Six Co := ⟨[],(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],(plus W2 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W2 W8),[],W5,[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 5 b e) (h8 : R 0 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2+w4,0,w7⟩ (support b)+
    dot ⟨w2+w8,0,w5,0,w1,0⟩ (support c)+
    dot ⟨w4,0,0,0,w3,w5⟩ (support d)+
    dot ⟨0,0,w7,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 5 b e) (h8 : R 0 c e) : False := by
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
    exact pay h1 h2 h3 h4 h5 h7 h8
      (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=6610825558510341120000000000000000000) (β:=147836964879360000000000000000000) (by decide) affine ((f2.hold z.2.2.1).add (f1.hold z.2.1))
end I29

namespace I30
def B : Int := 30
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[9],[39],[30],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[19, -1],[42],[30],[-9],[-9],[]⟩
def Q1 : Co := [-10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[42],[42],[23, 1],[-19, 1],[-19, 1],[]⟩
def Q2 : Co := [10]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[45],[60],[30],[-12],[-42],[-15]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[60],[60],[15],[-27],[-42],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [69, 3]=true := by decide +kernel
def W0 : Co := [30]
def W2 : Co := [23, 1]
def W4 : Co := [7, -1]
def W5 : Co := [8, 1]
def W8 : Co := [15]
def W9 : Co := [18]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],(plus W5 W8),[],W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W4 W5),W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,[],W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5+w8,0,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,0,w4+w5,w9⟩ (support d)+
    dot ⟨0,0,w9,0,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=69) (β:=3) (by decide) affine (f2.hold z.2.2.1)
end I30

namespace I31
def B : Int := 1392433008000
def P : Co := [-55136256, 92452352, -11207040, -27200, 17840, 312, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[429934166016, -12477510848, 469682624, 85354368, 2310271, 8225],[1749512228352, -72124387968, 3657374544, 338033448, 5644971, 18063],[1392433008000],[],[],[]⟩
def Q0 : Co := [-5201549391891840, -843403589895680, -33154013646560, -354162490720, -967862440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[854130658944, 246059544192, -5905701216, -420003792, -4359129, -11451],[1749512228352, -72124387968, 3657374544, 338033448, 5644971, 18063],[1319578062336, -59646877120, 3187691920, 252679080, 3334700, 9838],[-429934166016, 12477510848, -469682624, -85354368, -2310271, -8225],[-429934166016, 12477510848, -469682624, -85354368, -2310271, -8225],[]⟩
def Q1 : Co := [40580140461089280, -6747228719165440, -265232109172480, -2833299925760, -7742899520]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2360669523072, -258537055040, 6375383840, 505358160, 6669400, 19676],[2360669523072, -258537055040, 6375383840, 505358160, 6669400, 19676],[895381569408, -318183932160, 9563075760, 758037240, 10004100, 29514],[-854130658944, -246059544192, 5905701216, 420003792, 4359129, 11451],[-854130658944, -246059544192, 5905701216, 420003792, 4359129, 11451],[]⟩
def Q2 : Co := [-132911509475336640, 11559668903636640, 412917265795920, 3817832680920, 9662883600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1465287953664, 59646877120, -3187691920, -252679080, -3334700, -9838],[2784866016000],[1392433008000],[-357079220352, 72124387968, -3657374544, -338033448, -5644971, -18063],[-1749512228352, 72124387968, -3657374544, -338033448, -5644971, -18063],[-895381569408, 318183932160, -9563075760, -758037240, -10004100, -29514]⟩
def Q3 : Co := [56952777945049920, 2778192124589920, 150700966195600, 2202929661320, 6790777880]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2784866016000],[2784866016000],[1319578062336, -59646877120, 3187691920, 252679080, 3334700, 9838],[-1465287953664, -59646877120, 3187691920, 252679080, 3334700, 9838],[-2360669523072, 258537055040, -6375383840, -505358160, -6669400, -19676],[]⟩
def Q4 : Co := [40580140461089280, -6747228719165440, -265232109172480, -2833299925760, -7742899520]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [3063352617600, 139243300800]=true := by decide +kernel
def W0 : Co := [1319578062336, -59646877120, 3187691920, 252679080, 3334700, 9838]
def W2 : Co := [895381569408, -318183932160, 9563075760, 758037240, 10004100, 29514]
def W3 : Co := [72854945664, 59646877120, -3187691920, -252679080, -3334700, -9838]
def W4 : Co := [424196492928, 258537055040, -6375383840, -505358160, -6669400, -19676]
def W5 : Co := [611157294720, -186412667072, 2718009296, 167324712, 1024429, 1613]
def W8 : Co := [895381569408, -318183932160, 9563075760, 758037240, 10004100, 29514]
def W9 : Co := [424196492928, 258537055040, -6375383840, -505358160, -6669400, -19676]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],(plus W3 W4),W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w2,0,0⟩ (support c)+
    dot ⟨w9,0,0,0,w3+w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=3063352617600) (β:=139243300800) (by decide) affine (f1.hold z.2.1)
end I31

end Pan04
