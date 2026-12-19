import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I151
def B : Int := 3333505497745057613481900000
def P : Co := [-13372075091839, 33465683290076, -2404015968794, 11382002716, 19727841]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 17 := by decide +kernel
def H0 : Six Co := ⟨[2083924032202593698559326161, -379869535038109197971912943, 2261683616485091808731603, 3731500739784379867179],[2860920553699713834778316782, -408457819027388109579294066, 2225780913478013470268186, 3707022796309715533098],[2860920553699713834778316782, -408457819027388109579294066, 2225780913478013470268186, 3707022796309715533098],[],[],[]⟩
def Q0 : Co := [-683355030381652562065400727249713524785970, 4345206660874737787065034096682172830740, 6965495536304836315733809459759747230]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[5035663919757753434747937714, 66225560887367870860723818, -210267259795654177307478, -377948344017376116054],[6667010995490115226963800000],[3333505497745057613481900000],[-2236554610733263258618276071, -82670813842326518223676227, 315400889693481265961217, 566922516026064174081],[-3867901686465625050834138357, -16445252954958647362952409, 105133629897827088653739, 188974172008688058027],[-1631347075732361792215862286, 66225560887367870860723818, -210267259795654177307478, -377948344017376116054]⟩
def Q1 : Co := [26655299571322000691140866620076454499280, -77581475852422389190168384582331585760, -144815594109337037515482975112301520]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2236554610733263258618276071, 82670813842326518223676227, -315400889693481265961217, -566922516026064174081],[5570060108478320872100176071, 82670813842326518223676227, -315400889693481265961217, -566922516026064174081],[3333505497745057613481900000],[],[-2860920553699713834778316782, 408457819027388109579294066, -2225780913478013470268186, -3707022796309715533098],[-1631347075732361792215862286, 66225560887367870860723818, -210267259795654177307478, -377948344017376116054]⟩
def Q2 : Co := [422721037710688961077010777319796824450520, -3444783373584784212888294644589483241840, -5400591913057850080779491977277320680]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5890014473992995090744809379, 28588283989278911607381123, 35902703007078338463417, 24477943474664334081],[6667010995490115226963800000],[1631347075732361792215862286, -66225560887367870860723818, 210267259795654177307478, 377948344017376116054],[-1229573477967352042562454496, 342232258140020238718570248, -2015513653682359292960708, -3329074452292339417044],[-2860920553699713834778316782, 408457819027388109579294066, -2225780913478013470268186, -3707022796309715533098],[-776996521497120136218990621, 28588283989278911607381123, 35902703007078338463417, 24477943474664334081]⟩
def Q3 : Co := [122557182895093898664041357438147257895400, -960644958937419982385035371592313134800, -1512383865591051032262265896106260600]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[6667010995490115226963800000],[6667010995490115226963800000],[776996521497120136218990621, -28588283989278911607381123, -35902703007078338463417, -24477943474664334081],[-2083924032202593698559326161, 379869535038109197971912943, -2261683616485091808731603, -3731500739784379867179],[-2083924032202593698559326161, 379869535038109197971912943, -2261683616485091808731603, -3731500739784379867179],[]⟩
def Q4 : Co := [111421510204547701633207725871692987940770, 137803147499888797398464304081955131660, 92295836453401834823431388736135570]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [7300377040061676173525361000, 33335054977450576134819000]=true := by decide +kernel
def W1 : Co := [1229573477967352042562454496, -342232258140020238718570248, 2015513653682359292960708, 3329074452292339417044]
def W2 : Co := [1702158422012695821266037714, 66225560887367870860723818, -210267259795654177307478, -377948344017376116054]
def W3 : Co := [854350554235241655996871665, -37637276898088959253342695, 246169962802732515770895, 402426287492040450135]
def W4 : Co := [2799109309024490176129661643, -16445252954958647362952409, 105133629897827088653739, 188974172008688058027]
def W5 : Co := [1006981132765911216055821575, 424903071982346756942246475, -2330914543375840558921925, -3895996968318403591125]
def W6 : Co := [776996521497120136218990621, -28588283989278911607381123, -35902703007078338463417, -24477943474664334081]
def W9 : Co := [3806090441790401392185483218, 408457819027388109579294066, -2225780913478013470268186, -3707022796309715533098]
def L0 : Six Co := ⟨W6,(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W2,[],W4⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],[],[],W1,W5⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],(plus W4 W5),[],W3,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 5 b d) (h5 : R 5 c d) (h6 : R 0 a e) (h9 : R 5 d e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z9 : 0≤w9) :
    dot ⟨w6,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2,0,w4⟩ (support b)+
    dot ⟨w2,0,0,0,w1,w5⟩ (support c)+
    dot ⟨0,0,w4+w5,0,w3,w9⟩ (support d)+
    dot ⟨0,0,w9,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 5 b d) (h5 : R 5 c d) (h6 : R 0 a e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h2 h3 h4 h5 h6 h9
      (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=7300377040061676173525361000) (β:=33335054977450576134819000) (by decide) affine (f1.hold z.2.1)
end I151

namespace I152
def B : Int := 55957122752831800000000000000000
def P : Co := [2395618682562951842688, -4016192664223059169088, 7590458630805392352, 304293960731440, -1463601376920, -131347964, 66234, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[32866296203002788948563840144896, -130805255547373063048087431168, 176475854589616907577010560, -6210671603477768445440, -21268550936173294560, 917439321618432, 680866736904],[45296752003353143408680713918592, 702609680496470312194704907264, -831194262332747647048710880, 77436149956793393077120, 108384012166363817880, -7805086047013536, -3799233721242],[38739318727764050595336829803008, 561704838258423786329025319936, -293612406287618595476213120, -48701782476488972101120, 32200744593772081120, 1037875372700736, -857598601608],[],[],[]⟩
def Q0 : Co := [-102020295459268764036342744228490325820160, 463986315609463906371101833781347094400, -789895614839465633817871422795478400, 257862961705108519980691611051200, 38103288099474247008330829200, -15878156026135335142254120]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[99483789705313245539883126226304, -833414936043843375242792338432, 1007670116922364554625721440, -83646821560271161522560, -129652563102537112440, 8722525368631968, 4480100458146],[111914245505663600000000000000000],[55957122752831800000000000000000],[-55459450944772710945733906100928, -304738452507172220322563096576, 894610711362502031147251920, -192312234451662431990080, -124909176826974252420, 13723161790380624, 4752886047903],[-67889906745123065405850779874624, -1138153388551015595565355435008, 1902280828284866585772973360, -275959056011933593512640, -254561739929511364860, 22445687159012592, 9232986506049],[-12430455800350354460116873773696, -833414936043843375242792338432, 1007670116922364554625721440, -83646821560271161522560, -129652563102537112440, 8722525368631968, 4480100458146]⟩
def Q1 : Co := [247013326618803837263579649961887321763840, -2939825844213223500285076903226157465600, 3946099294855811541794389819110681600, -1089088573314407122870018930828800, -196766380366400759115119500800, 69620126707257691447658880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[55459450944772710945733906100928, 304738452507172220322563096576, -894610711362502031147251920, 192312234451662431990080, 124909176826974252420, -13723161790380624, -4752886047903],[94198769672536761541070735903936, 866443290765596006651588416512, -1188223117650120626623465040, 143610451975173459888960, 157109921420746333540, -12685286417679888, -5610484649511],[38739318727764050595336829803008, 561704838258423786329025319936, -293612406287618595476213120, -48701782476488972101120, 32200744593772081120, 1037875372700736, -857598601608],[-6557433275589092813343884115584, -140904842238046525865679587328, 537581856045129051572497760, -126137932433282365178240, -76183267572591736760, 8842961419714272, 2941635119634],[-45296752003353143408680713918592, -702609680496470312194704907264, 831194262332747647048710880, -77436149956793393077120, -108384012166363817880, 7805086047013536, 3799233721242],[-12430455800350354460116873773696, -833414936043843375242792338432, 1007670116922364554625721440, -83646821560271161522560, -129652563102537112440, 8722525368631968, 4480100458146]⟩
def Q2 : Co := [9337624900725415548063223007181918026240, 388815991654368461499801128677835718400, -1289753307751040425516545152508742400, 508792221360835260136647495203200, 57464126751200411588731111200, -29161154890269459407434320]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[55459450944772710945733906100928, 304738452507172220322563096576, -894610711362502031147251920, 192312234451662431990080, 124909176826974252420, -13723161790380624, -4752886047903],[111416573697604510945733906100928, 304738452507172220322563096576, -894610711362502031147251920, 192312234451662431990080, 124909176826974252420, -13723161790380624, -4752886047903],[55957122752831800000000000000000],[],[-38739318727764050595336829803008, -561704838258423786329025319936, 293612406287618595476213120, 48701782476488972101120, -32200744593772081120, -1037875372700736, 857598601608],[-38739318727764050595336829803008, -561704838258423786329025319936, 293612406287618595476213120, 48701782476488972101120, -32200744593772081120, -1037875372700736, 857598601608]⟩
def Q3 : Co := [129654037058136735534999514326014569303040, 1092533284020215713224205048577226406400, -903185773186846199821246123715110400, 98831461657542092710727428627200, 51469078378927051087143595200, -9057929840630636668506720]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[111914245505663600000000000000000],[111914245505663600000000000000000],[12430455800350354460116873773696, 833414936043843375242792338432, -1007670116922364554625721440, 83646821560271161522560, 129652563102537112440, -8722525368631968, -4480100458146],[-32866296203002788948563840144896, 130805255547373063048087431168, -176475854589616907577010560, 6210671603477768445440, 21268550936173294560, -917439321618432, -680866736904],[-32866296203002788948563840144896, 130805255547373063048087431168, -176475854589616907577010560, 6210671603477768445440, 21268550936173294560, -917439321618432, -680866736904],[]⟩
def Q4 : Co := [-283984693118397224310299643066593483272960, 994490252929175419189968892189748246400, -963264599078459282638727120091350400, 223601928590921250041952395947200, 49729887136799049430913965200, -15522885950222260229463720]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [124112898265780932400000000000000, 55957122752831800000000000000]=true := by decide +kernel
def W1 : Co := [26308862927413696135219956029312, -271710097785419588913767018496, 714057710634745959149508320, -132348604036760133623680, -97451818508765031320, 9760400741332704, 3622501856538]
def W2 : Co := [26308862927413696135219956029312, -271710097785419588913767018496, 714057710634745959149508320, -132348604036760133623680, -97451818508765031320, 9760400741332704, 3622501856538]
def W3 : Co := [6557433275589092813343884115584, 140904842238046525865679587328, -537581856045129051572497760, 126137932433282365178240, 76183267572591736760, -8842961419714272, -2941635119634]
def W4 : Co := [17217804025067749404663170196992, -561704838258423786329025319936, 293612406287618595476213120, 48701782476488972101120, -32200744593772081120, -1037875372700736, 857598601608]
def W5 : Co := [48902017669183618132390021985344, 163833610269125694456883509248, -357028855317372979574754160, 66174302018380066811840, 48725909254382515660, -4880200370666352, -1811250928269]
def W6 : Co := [12430455800350354460116873773696, 833414936043843375242792338432, -1007670116922364554625721440, 83646821560271161522560, 129652563102537112440, -8722525368631968, -4480100458146]
def W7 : Co := [44024338760540534594149220125376, -1138153388551015595565355435008, 1902280828284866585772973360, -275959056011933593512640, -254561739929511364860, 22445687159012592, 9232986506049]
def W8 : Co := [22593154741769921997170065956032, 435543708054545283370650527744, -1071086565952118938724262480, 198522906055140200435520, 146177727763147546980, -14640601111999056, -5433752784807]
def L0 : Six Co := ⟨W6,W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],(plus W2 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],W5,[],W1,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w6,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2+w4,0,w7⟩ (support b)+
    dot ⟨w2,0,w5,0,w1,w8⟩ (support c)+
    dot ⟨w4,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,w7+w8,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h1 h2 h3 h4 h5 h6 h7 h8
      (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=124112898265780932400000000000000) (β:=55957122752831800000000000000) (by decide) affine (f2.hold z.2.2.1)
end I152

namespace I153
def B : Int := 11484480456000000
def P : Co := [-50894806113, 95209229745, -799779270, -767290, 7335, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[8886259364718825, 118749556530000, 56274645950, -1145278800, -1311975],[8886259364718825, 118749556530000, 56274645950, -1145278800, -1311975],[7796291148416682, 317020949894736, 60413226748, -2741528016, -3045798],[],[],[]⟩
def Q0 : Co := [266903467325807568480, -300698157972042720, -1647676565468640, -1427626438560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[20352297123966222, -383319253558944, 95994968708, 4094439264, 4311342],[22968960912000000],[11484480456000000],[-11305350244550691, 107699839252632, 82342678526, -919793592, -1101051],[-13922014032584469, -275619414306312, 178337647234, 3174645672, 3210291],[-2616663788033778, -383319253558944, 95994968708, 4094439264, 4311342]⟩
def Q1 : Co := [-526416270024971829600, 2680869011421074400, 12162516360472800, 10104061111200]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[11305350244550691, -107699839252632, -82342678526, 919793592, 1101051],[19101641392967373, 209321110642104, -21929451778, -1821734424, -1944747],[7796291148416682, 317020949894736, 60413226748, -2741528016, -3045798],[-1089968216302143, 198271393364736, 4138580798, -1596249216, -1733823],[-8886259364718825, -118749556530000, -56274645950, 1145278800, 1311975],[-2616663788033778, -383319253558944, 95994968708, 4094439264, 4311342]⟩
def Q2 : Co := [27658990998460304640, -1412853865873032960, -4708960239755520, -3559114702080]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[11305350244550691, -107699839252632, -82342678526, 919793592, 1101051],[22789830700550691, -107699839252632, -82342678526, 919793592, 1101051],[11484480456000000],[],[-7796291148416682, -317020949894736, -60413226748, 2741528016, 3045798],[-7796291148416682, -317020949894736, -60413226748, 2741528016, 3045798]⟩
def Q3 : Co := [-836346436780664852520, -56875474741015720, 6859779590016360, 7452397630440]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[22968960912000000],[22968960912000000],[2616663788033778, 383319253558944, -95994968708, -4094439264, -4311342],[-6269595576685047, 264569697028944, -152269614658, -2949160464, -2999367],[-8886259364718825, -118749556530000, -56274645950, 1145278800, 1311975],[]⟩
def Q4 : Co := [1068200248481368809000, -910441512834983000, -12665659145265000, -12569717601000]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [25610391416880000, 114844804560000]=true := by decide +kernel
def W1 : Co := [5179627360382904, -66298303664208, 156408195456, 1352911248, 1265544]
def W2 : Co := [5179627360382904, -66298303664208, 156408195456, 1352911248, 1265544]
def W3 : Co := [1089968216302143, -198271393364736, -4138580798, 1596249216, 1733823]
def W4 : Co := [3688189307583318, -317020949894736, -60413226748, 2741528016, 3045798]
def W5 : Co := [10215382028248548, 90571554112104, -78204097728, -676455624, -632772]
def W6 : Co := [2616663788033778, 383319253558944, -95994968708, -4094439264, -4311342]
def W7 : Co := [9046946879415531, -275619414306312, 178337647234, 3174645672, 3210291]
def W8 : Co := [5035754667865644, 156869857776312, -234612293184, -2029366872, -1898316]
def L0 : Six Co := ⟨[],(plus W1 W6),W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],(plus W2 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],W5,[],W1,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w1+w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2+w4,0,w7⟩ (support b)+
    dot ⟨w2,0,w5,0,w1,w8⟩ (support c)+
    dot ⟨w4,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,w7+w8,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h1 h2 h3 h4 h5 h6 h7 h8
      (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=25610391416880000) (β:=114844804560000) (by decide) affine (f2.hold z.2.2.1)
end I153

namespace I154
def B : Int := 312340000000
def P : Co := [-2460163199, 4524356212, -29206346, 18708, 81]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 17 := by decide +kernel
def H0 : Six Co := ⟨[184186728598, -6509190118, 14632146, 29646],[255339760168, -5506656688, 10695336, 20736],[255339760168, -5506656688, 10695336, 20736],[],[],[]⟩
def Q0 : Co := [-6511250398760, 36102331440, 43283160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[553526968430, -1002533430, 3936810, 8910],[624680000000],[312340000000],[-190770905827, 94547457, -705429, -729],[-503110905827, 94547457, -705429, -729],[-71153031570, -1002533430, 3936810, 8910]⟩
def Q1 : Co := [-438983872200, -1890151200, -1603800]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[310388780084, -1191628344, 5347668, 10368],[381541811654, -189094914, 1410858, 1458],[312340000000],[],[-255339760168, 5506656688, -10695336, -20736],[-71153031570, -1002533430, 3936810, 8910]⟩
def Q2 : Co := [3683545409360, -71869203840, -95495760]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[431957874257, -1097080887, 4642239, 9639],[503110905827, -94547457, 705429, 729],[312340000000],[-69201811654, 189094914, -1410858, -1458],[-381541811654, 189094914, -1410858, -1458],[-71153031570, -1002533430, 3936810, 8910]⟩
def Q3 : Co := [-438983872200, -1890151200, -1603800]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[624680000000],[624680000000],[71153031570, 1002533430, -3936810, -8910],[-184186728598, 6509190118, -14632146, -29646],[-184186728598, 6509190118, -14632146, -29646],[]⟩
def Q4 : Co := [3705672733800, 39547174800, 55420200]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [677777800000, 3123400000]=true := by decide +kernel
def W1 : Co := [184186728598, -6509190118, 14632146, 29646]
def W4 : Co := [241186968430, -1002533430, 3936810, 8910]
def W5 : Co := [241186968430, -1002533430, 3936810, 8910]
def W6 : Co := [71153031570, 1002533430, -3936810, -8910]
def W7 : Co := [121569094173, 94547457, -705429, -729]
def W8 : Co := [126202051486, 5317561774, -9284478, -19278]
def W9 : Co := [121569094173, 94547457, -705429, -729]
def L0 : Six Co := ⟨W6,W1,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],[],W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],[],W1,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W4,[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h4 : R 4 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w1 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w6,w1,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,0,w4,w7⟩ (support b)+
    dot ⟨0,w5,0,0,w1,w8⟩ (support c)+
    dot ⟨0,w4,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h4 : R 4 b d) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h4 h5 h6 h7 h8 h9
      (val t W1) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=677777800000) (β:=3123400000) (by decide) affine (f2.hold z.2.2.1)
end I154

end Pan04
