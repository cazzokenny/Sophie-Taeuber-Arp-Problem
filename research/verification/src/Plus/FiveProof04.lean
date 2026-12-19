import Plus.FivePrice
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e : Box}
open Mixed
namespace C16
def B : Int := 131926858519470675840000000000000000000000000
def P : Co := [1900057928480233470016572424566561, -3044395919164902849325135677919272, 323005441575054406134436214588, -11371102925856805511808344, 120177045033931605670, 1168072640499816, -25241605252, 9368, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-44777484103105134875041550495631935393973141, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449],[-12265575637808891751212563290708478702765293, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[119661282881661784088787436709291521297234707, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]⟩
def Q0 : Co := [-75848499549754908844407729715277815454084130429491670, -43207481852532767506383421517050331899702132444620, 1720270435630453625569237335155730752289006950, -613891105271114379357664013961297159400, -286124554629899458298627661978091050, 544170992789928097359990596980, 11242094220418810049568730]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[25308616980594179106951911803812672520845870, 101900461909134648117374945007570523046790, -6147528136387939686003034813715499530, 98885218456681124911237404055950, 414480543610237287337049450, -18197841482666065121230, 30663008554690290, 776735104570],[44777484103105134875041550495631935393973141, -80853170433788348268231762192481055659503, 5958148948076128285055933589119863921, -105881103121660112600692199832915, -421857186357060195636870865, 18953385237386882652611, -23468249171502453, -755151696449],[32511908465296243123828987204923456691207848, 72998564810389116003088579377391588272216, -5768769759764316884108832364524228312, 112876987786639100290146995609880, 429233829103883103936692280, -19708928992107700183992, 16273489788314616, 733568288328],[44777484103105134875041550495631935393973141, -80853170433788348268231762192481055659503, 5958148948076128285055933589119863921, -105881103121660112600692199832915, -421857186357060195636870865, 18953385237386882652611, -23468249171502453, -755151696449],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000]⟩
def Q1 : Co := [-29038900712572572445126354059012347711776227695211570, 111572603602230243026805314836262865954731127673980, -4232055271599118977890128410737839131505251550, 1283660114799109377991877960443244222600, 704065984903419887149694613613590450, -1450294183655164176287942132420, -28354375194974065713363170]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[131926858519470675840000000000000000000000000],[44777484103105134875041550495631935393973141, -80853170433788348268231762192481055659503, 5958148948076128285055933589119863921, -105881103121660112600692199832915, -421857186357060195636870865, 18953385237386882652611, -23468249171502453, -755151696449],[19468867122510955768089638691819262873127271, -182753632342922996385606707200051578706293, 12105677084464067971058968402835363451, -204766321578341237511929603888865, -836337729967297482973920315, 37151226720052947773841, -54131257726192743, -1531886801019],[-25308616980594179106951911803812672520845870, -101900461909134648117374945007570523046790, 6147528136387939686003034813715499530, -98885218456681124911237404055950, -414480543610237287337049450, 18197841482666065121230, -30663008554690290, -776735104570],[106618241538876496733048088196187327479154130, -101900461909134648117374945007570523046790, 6147528136387939686003034813715499530, -98885218456681124911237404055950, -414480543610237287337049450, 18197841482666065121230, -30663008554690290, -776735104570],[131926858519470675840000000000000000000000000]⟩
def Q2 : Co := [78964596365291013318442674368944551505468252038619800, -40881570315005055374144627721202214405820394057200, 1138460394791654192033749073051560272296717000, -224992366598223900215157104779868164000, -195220433385659434416395857134663000, 568801053216621090108564038800, 8882115432432113301143800]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[119661282881661784088787436709291521297234707, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[-12265575637808891751212563290708478702765293, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[-44777484103105134875041550495631935393973141, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449],[87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]⟩
def Q3 : Co := [-75848499549754908844407729715277815454084130429491670, -43207481852532767506383421517050331899702132444620, 1720270435630453625569237335155730752289006950, -613891105271114379357664013961297159400, -286124554629899458298627661978091050, 544170992789928097359990596980, 11242094220418810049568730]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[12265575637808891751212563290708478702765293, -153851735244177464271320341569872643931719, 11726918707840445169164765953644092233, -218758090908299212890839195442795, -851091015460943299573563145, 38662314229494582836603, -39741738959817069, -1488719984777],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[12265575637808891751212563290708478702765293, -153851735244177464271320341569872643931719, 11726918707840445169164765953644092233, -218758090908299212890839195442795, -851091015460943299573563145, 38662314229494582836603, -39741738959817069, -1488719984777],[-32511908465296243123828987204923456691207848, -72998564810389116003088579377391588272216, 5768769759764316884108832364524228312, -112876987786639100290146995609880, -429233829103883103936692280, 19708928992107700183992, -16273489788314616, -733568288328]⟩
def Q4 : Co := [101771303446791376815499139120623427114476236515575110, 15723930417840347360106155919040012250493531272460, -346945994453442465282095332625182645369479350, 169114462341343280938607172259218260200, 63403557742038463863956567477254650, -206848855141313108540603100340, -3011928678295667686918090]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [411229210691042043660864000000000000000000000,13192685851947067584000000000000000000000]=true := by decide +kernel
def W0 : Co := [119661282881661784088787436709291521297234707, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777]
def W1 : Co := []
def W2 : Co := [151395725641981631608089638691819262873127271, -182753632342922996385606707200051578706293, 12105677084464067971058968402835363451, -204766321578341237511929603888865, -836337729967297482973920315, 37151226720052947773841, -54131257726192743, -1531886801019]
def W3 : Co := []
def W4 : Co := [13043041342785287355739348513104193818080577, 255752197153312112388695286577443166978509, -17874446844228384855167800767359591763, 317643309364980337802076599498745, 1265571559071180586910612595, -56860155712160647957833, 70404747514507359, 2265455089347]
def W5 : Co := [106618241538876496733048088196187327479154130, -101900461909134648117374945007570523046790, 6147528136387939686003034813715499530, -98885218456681124911237404055950, -414480543610237287337049450, 18197841482666065121230, -30663008554690290, -776735104570]
def W6 : Co := [87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]
def W7 : Co := [57043059740914026626254113786340414096738434, -234704905677965812539552103762353699591222, 17685067655916573454220699542763956154, -324639194029959325491531395275710, -1272948201818003495210434010, 57615699466881465489214, -63209988131319522, -2243871681226]
def W8 : Co := []
def W9 : Co := [87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],(plus (plus W1 W2) W8),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],W6,W7⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1+w2+w8,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
    dot ⟨w8+w9,0,0,0,w6,w7⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=13192685851947067584000000000000000000000) (α:=411229210691042043660864000000000000000000000) (by decide) affine f1 z.2.1
end C16
namespace C17
def B : Int := 20000
def P : Co := [8976, -46648, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-4676, -1],[3324, -1],[8000],[20000],[20000],[15324, -1]⟩
def Q0 : Co := [5]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4676, 1],[8000],[8000],[4676, 1],[20000],[20000]⟩
def Q1 : Co := [-10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[20000],[8000],[3324, -1],[-4676, -1],[15324, -1],[20000]⟩
def Q2 : Co := [5]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[20000],[20000],[20000],[],[-8000],[12000]⟩
def Q3 : Co := [0]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[],[20000],[20000],[20000],[12000],[-8000]⟩
def Q4 : Co := [0]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [65352,2]=true := by decide +kernel
def W0 : Co := [23324, -1]
def W1 : Co := []
def W2 : Co := [23324, -1]
def W3 : Co := []
def W4 : Co := [4676, 1]
def W5 : Co := [15324, -1]
def W6 : Co := [15324, -1]
def W7 : Co := [4676, 1]
def W8 : Co := []
def W9 : Co := [12000]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],W6,[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],[],(plus (plus W6 W7) W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,w6,0,0,0⟩ (support a)+
    dot ⟨w2,w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=2) (α:=65352) (by decide) affine f1 z.2.1
end C17
namespace C18
def B : Int := 20000
def P : Co := [8976, -46648, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-4676, -1],[3324, -1],[8000],[20000],[20000],[15324, -1]⟩
def Q0 : Co := [5]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4676, 1],[8000],[8000],[4676, 1],[20000],[20000]⟩
def Q1 : Co := [-10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[20000],[8000],[3324, -1],[-4676, -1],[15324, -1],[20000]⟩
def Q2 : Co := [5]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[20000],[20000],[20000],[],[-8000],[12000]⟩
def Q3 : Co := [0]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[],[20000],[20000],[20000],[12000],[-8000]⟩
def Q4 : Co := [0]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [65352,2]=true := by decide +kernel
def W0 : Co := [23324, -1]
def W1 : Co := []
def W2 : Co := [23324, -1]
def W3 : Co := []
def W4 : Co := [4676, 1]
def W5 : Co := [15324, -1]
def W6 : Co := [15324, -1]
def W7 : Co := [4676, 1]
def W8 : Co := []
def W9 : Co := [12000]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],W6,[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],(plus (plus W1 W2) W8),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],[],(plus W6 W7)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,w6,0,0,0⟩ (support a)+
    dot ⟨w2,w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1+w2+w8,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
    dot ⟨w8+w9,0,0,0,0,w6+w7⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=2) (α:=65352) (by decide) affine f1 z.2.1
end C18
namespace C19
def B : Int := 1560000000
def P : Co := [237314637, -411518933, 58399, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 17 := by decide +kernel
def H0 : Six Co := ⟨[-464822622, 174532, 2],[1095177378, 174532, 2],[1560000000],[1560000000],[785607933, -183798, -3],[320785311, -9266, -1]⟩
def Q0 : Co := [-3085320, -40]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[464822622, -174532, -2],[785607933, -183798, -3],[1250430555, -358330, -5],[464822622, -174532, -2],[785607933, -183798, -3],[1250430555, -358330, -5]⟩
def Q1 : Co := [21631920, 240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1560000000],[785607933, -183798, -3],[320785311, -9266, -1],[-464822622, 174532, 2],[1095177378, 174532, 2],[1560000000]⟩
def Q2 : Co := [-3085320, -40]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1560000000],[1560000000],[1560000000],[464822622, -174532, -2],[-785607933, 183798, 3],[774392067, 183798, 3]⟩
def Q3 : Co := [-7730640, -80]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[464822622, -174532, -2],[-785607933, 183798, 3],[774392067, 183798, 3],[1560000000],[1560000000],[1560000000]⟩
def Q4 : Co := [-7730640, -80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H0) [4856748000,156000]=true := by decide +kernel
def W0 : Co := [1571215866, -367596, -6]
def W1 : Co := []
def W2 : Co := [1571215866, -367596, -6]
def W3 : Co := [309569445, 358330, 5]
def W4 : Co := [929645244, -349064, -4]
def W5 : Co := [1095177378, 174532, 2]
def W6 : Co := [1095177378, 174532, 2]
def W7 : Co := [929645244, -349064, -4]
def W8 : Co := [309569445, 358330, 5]
def W9 : Co := []
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],W6,[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,W7,[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],(plus (plus W1 W2) W8),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,(plus (plus W4 W5) W9),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W8,(plus (plus W6 W7) W9),[],[],[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h9 : R 4 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,w6,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,w7,0⟩ (support b)+
    dot ⟨0,w5,0,w1+w2+w8,0,0⟩ (support c)+
    dot ⟨0,0,0,w3,w4+w5+w9,0⟩ (support d)+
    dot ⟨w8,w6+w7+w9,0,0,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 4 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=156000) (α:=4856748000) (by decide) affine f0 z.1
end C19
namespace C20
def B : Int := 117249833291143629600000000000000000000
def P : Co := [85627860851366886076060157, -538534201889125845308762119, -178118113813081055931783, 93949495171014945205, -6134985188126105, 23418593403, 3221219, 23]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-45067200627141919551942429803409063814, -5393492854164509648471476549706796, 8809610065155697269565884407190, -707043260625288971717524520, 4046303247451165555590, 388898013657950484, 2714472381866],[72182632664001710048057570196590936186, -5393492854164509648471476549706796, 8809610065155697269565884407190, -707043260625288971717524520, 4046303247451165555590, 388898013657950484, 2714472381866],[117249833291143629600000000000000000000],[117249833291143629600000000000000000000],[114272584849225321006474896670655592864, 10108418725167885917603966897078496, -7384848382792607657322408901440, 433259534895700500699203520, -833952693264615279840, -213252037061594784, -1556470098816],[-2977248441918308593525103329344407136, 10108418725167885917603966897078496, -7384848382792607657322408901440, 433259534895700500699203520, -833952693264615279840, -213252037061594784, -1556470098816]⟩
def Q0 : Co := [-2105429565325853582283191610123042183960977280, -7086153682211741043059320136295164738841600, 502796393227116003191907628617696019200, -1834115021534520557854570427635200, -257587676733352286523296534400, -1836954389754902568030720]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[35606664377623124102894572259693773258, -121445631783729293649939073417194588, 30706615226598016416478522322070, -1412801895414183638415527560, -3868406246837782802730, 589872271399833252, 4601311596298],[60176659291692622059051214901704531907, -3165745237474926655764261725146602, -4404805032577848634782942203595, 353521630312644485858762260, -2023151623725582777795, -194449006828975242, -1357236190933],[105243859918834541610993644705113595721, 2227747616689582992707214824560194, -13214415097733545904348826610785, 1060564890937933457576286780, -6069454871176748333385, -583347020486925726, -4071708572799],[45067200627141919551942429803409063814, 5393492854164509648471476549706796, -8809610065155697269565884407190, 707043260625288971717524520, -4046303247451165555590, -388898013657950484, -2714472381866],[42089952185223610958417326474064656678, 15501911579332395566075443446785292, -16194458447948304926888293308630, 1140302795520989472416728040, -4880255940715780835430, -602150050719545268, -4270942480682],[77696616562846735061311898733758429936, -105943720204396898083863629970409296, 14512156778649711489590229013440, -272499099893194165998799520, -8748662187553563638160, -12277779319712016, 330369115616]⟩
def Q1 : Co := [201892781826311388103634905369408220292222141600, -50914740884014818962615083075716182669448000, 1756725611843517120923573726141290776000, 18635346718832042947242632290944000, -498645646883557692118407132000, -4617160097144775607281600]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[117249833291143629600000000000000000000],[60176659291692622059051214901704531907, -3165745237474926655764261725146602, -4404805032577848634782942203595, 353521630312644485858762260, -2023151623725582777795, -194449006828975242, -1357236190933],[24569994914069497956156642642010758649, 118279886546254366994174811692047986, -35111420259175865051261464525665, 1766323525726828124274289820, 1845254623112200024935, -784321278228808494, -5958547787231],[-35606664377623124102894572259693773258, 121445631783729293649939073417194588, -30706615226598016416478522322070, 1412801895414183638415527560, 3868406246837782802730, -589872271399833252, -4601311596298],[81643168913520505497105427740306226742, 121445631783729293649939073417194588, -30706615226598016416478522322070, 1412801895414183638415527560, 3868406246837782802730, -589872271399833252, -4601311596298],[117249833291143629600000000000000000000]⟩
def Q2 : Co := [-315010760506024086487261203591050521592954551320, 61932309954229181826040428395955473859924600, -2320067666351575469502774021936235465200, -12881868580012300478945478693238800, 892285401449453746723969931400, 7317869924942853829399320]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[117249833291143629600000000000000000000],[117249833291143629600000000000000000000],[117249833291143629600000000000000000000],[45067200627141919551942429803409063814, 5393492854164509648471476549706796, -8809610065155697269565884407190, 707043260625288971717524520, -4046303247451165555590, -388898013657950484, -2714472381866],[-60176659291692622059051214901704531907, 3165745237474926655764261725146602, 4404805032577848634782942203595, -353521630312644485858762260, 2023151623725582777795, 194449006828975242, 1357236190933],[57073173999451007540948785098295468093, 3165745237474926655764261725146602, 4404805032577848634782942203595, -353521630312644485858762260, 2023151623725582777795, 194449006828975242, 1357236190933]⟩
def Q3 : Co := [-10745377742405002729201256938536802311612646280, -7805166560736258854805903525388710129196600, 809285398475512474545672449154554129200, -6322118558825659189948281983145200, -469280377439007021843740079400, -3203634918223163185061720]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[35606664377623124102894572259693773258, -121445631783729293649939073417194588, 30706615226598016416478522322070, -1412801895414183638415527560, -3868406246837782802730, 589872271399833252, 4601311596298],[-42089952185223610958417326474064656678, -15501911579332395566075443446785292, 16194458447948304926888293308630, -1140302795520989472416728040, 4880255940715780835430, 602150050719545268, 4270942480682],[2977248441918308593525103329344407136, -10108418725167885917603966897078496, 7384848382792607657322408901440, -433259534895700500699203520, 833952693264615279840, 213252037061594784, 1556470098816],[117249833291143629600000000000000000000],[117249833291143629600000000000000000000],[117249833291143629600000000000000000000]⟩
def Q4 : Co := [125968785987443554695110746770302145796306033280, 3873751172733637034439878341444583677561600, -748739737194570129158379781977305459200, 2402755441540437279505698813075200, 333228299606463253761473814400, 2339879480179987530974720]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [393713215208331193833840000000000000000,11724983329114362960000000000000000]=true := by decide +kernel
def W0 : Co := [102266611476916233017468541375769188585, 12336166341857468910311181721638690, -20599263480526153561671235512225, 1493824425833633958275490300, -6903407564441363613225, -796599057548520510, -5628178671615]
def W1 : Co := []
def W2 : Co := [102266611476916233017468541375769188585, 12336166341857468910311181721638690, -20599263480526153561671235512225, 1493824425833633958275490300, -6903407564441363613225, -796599057548520510, -5628178671615]
def W3 : Co := [12005973372309087989006355294886404279, -2227747616689582992707214824560194, 13214415097733545904348826610785, -1060564890937933457576286780, 6069454871176748333385, 583347020486925726, 4071708572799]
def W4 : Co := [80673865004765043654837002063102837072, -116052138929564784001467596867487792, 21897005161442319146912637914880, -705758634788894666698003040, -7914709494288948358320, 200974257741882768, 1886839214432]
def W5 : Co := [81643168913520505497105427740306226742, 121445631783729293649939073417194588, -30706615226598016416478522322070, 1412801895414183638415527560, 3868406246837782802730, -589872271399833252, -4601311596298]
def W6 : Co := [72182632664001710048057570196590936186, -5393492854164509648471476549706796, 8809610065155697269565884407190, -707043260625288971717524520, 4046303247451165555590, 388898013657950484, 2714472381866]
def W7 : Co := [80673865004765043654837002063102837072, -116052138929564784001467596867487792, 21897005161442319146912637914880, -705758634788894666698003040, -7914709494288948358320, 200974257741882768, 1886839214432]
def W8 : Co := [39553216728296894538688101266241570064, 105943720204396898083863629970409296, -14512156778649711489590229013440, 272499099893194165998799520, 8748662187553563638160, 12277779319712016, -330369115616]
def W9 : Co := []
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],[],W6⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,W7,[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],(plus (plus W1 W2) W8),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,(plus (plus W4 W5) W9),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W8,(plus W7 W9),W6,[],[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h9 : R 4 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,0,w6⟩ (support a)+
    dot ⟨w2,w4,0,w0,w7,0⟩ (support b)+
    dot ⟨0,w5,0,w1+w2+w8,0,0⟩ (support c)+
    dot ⟨0,0,0,w3,w4+w5+w9,0⟩ (support d)+
    dot ⟨w8,w7+w9,w6,0,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 5 a e) (h7 : R 4 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=11724983329114362960000000000000000) (α:=393713215208331193833840000000000000000) (by decide) affine f3 z.2.2.2.1
end C20
end Five
