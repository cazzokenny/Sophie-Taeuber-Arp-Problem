import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I183
def B : Int := 71706458138486666496000000000000
def P : Co := [5799800821637953125, -13269268182527418750, 63274465926896875, -10648360622500, -10419199125, -31870, 229]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[21511937441545999948800000000000],[93218395580032666444800000000000],[71706458138486666496000000000000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[77294019402789441290181985940625, -544582149964270268800511715625, 149192235051791760460246250, 79664171056139521388750, -2665076679024897675, -1509519859374741],[77294019402789441290181985940625, -544582149964270268800511715625, 149192235051791760460246250, 79664171056139521388750, -2665076679024897675, -1509519859374741],[55782081961243441341381985940625, -544582149964270268800511715625, 149192235051791760460246250, 79664171056139521388750, -2665076679024897675, -1509519859374741],[-21511937441545999948800000000000],[-21511937441545999948800000000000],[]⟩
def Q1 : Co := [45779131883115453144071275465923857114181250, -17749636850865556646899287250488990495000, -5614287256161878973834936039363406500, 365200558653600511143965671768200, 99504375801167591445566323890]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[76856366066474112503546916000000, -196564672819114224850404000000, 27699398838715003700800000, 22776997372796651200000, -465667077706976000, -429469440625920],[106638951337472497756093458000000, -116208950944178779049202000000, 13849699419357501850400000, 11388498686398325600000, -232833538853488000, -214734720312960],[71706458138486666496000000000000],[-21511937441545999948800000000000],[-77294019402789441290181985940625, 544582149964270268800511715625, -149192235051791760460246250, -79664171056139521388750, 2665076679024897675, 1509519859374741],[-437653336315328786635069940625, 348017477145156043950107715625, -121492836213076756759446250, -56887173683342870188750, 2199409601317921675, 1080050418748821]⟩
def Q2 : Co := [-29387247420648882332992031659805674896000000, 7304873186703186768009413636716812800000, 2925980668472664241376155575855360000, -155293233269136778205813995008000, -50578703009393860588153881600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[113630331005974947739453458000000, -80355721874935445801202000000, 13849699419357501850400000, 11388498686398325600000, -232833538853488000, -214734720312960],[143412916276973332992000000000000],[71706458138486666496000000000000],[-34932493198985831260093458000000, 116208950944178779049202000000, -13849699419357501850400000, -11388498686398325600000, 232833538853488000, 214734720312960],[-106638951337472497756093458000000, 116208950944178779049202000000, -13849699419357501850400000, -11388498686398325600000, 232833538853488000, 214734720312960],[-29782585270998385252546542000000, -80355721874935445801202000000, 13849699419357501850400000, 11388498686398325600000, -232833538853488000, -214734720312960]⟩
def Q3 : Co := [-2889101535115116951890007410066580480000000, 405644037398521510977969874366464000000, 237904049593504655083633022156800000, -9293639447200071124317143040000, -4027161581474686117060608000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[143412916276973332992000000000000],[143412916276973332992000000000000],[29782585270998385252546542000000, 80355721874935445801202000000, -13849699419357501850400000, -11388498686398325600000, 232833538853488000, 214734720312960],[-76856366066474112503546916000000, 196564672819114224850404000000, -27699398838715003700800000, -22776997372796651200000, 465667077706976000, 429469440625920],[-77294019402789441290181985940625, 544582149964270268800511715625, -149192235051791760460246250, -79664171056139521388750, 2665076679024897675, 1509519859374741],[]⟩
def Q4 : Co := [-13502782927351453859189236396051601738181250, 10039119626763848367911903739405713695000, 2450402538095710077375147441351246500, -200613685937263661813834533720200, -44898511210299044740351834290]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [157395675613978232958720000000000, 71706458138486666496000000000]=true := by decide +kernel
def W0 : Co := [55782081961243441341381985940625, -544582149964270268800511715625, 149192235051791760460246250, 79664171056139521388750, -2665076679024897675, -1509519859374741]
def W1 : Co := [15924376177243225154618014059375, 544582149964270268800511715625, -149192235051791760460246250, -79664171056139521388750, 2665076679024897675, 1509519859374741]
def W2 : Co := [55344428624928112554746916000000, -196564672819114224850404000000, 27699398838715003700800000, 22776997372796651200000, -465667077706976000, -429469440625920]
def W5 : Co := [41923872867488281243453458000000, -80355721874935445801202000000, 13849699419357501850400000, 11388498686398325600000, -232833538853488000, -214734720312960]
def W7 : Co := [437653336315328786635069940625, -348017477145156043950107715625, 121492836213076756759446250, 56887173683342870188750, -2199409601317921675, -1080050418748821]
def W8 : Co := [29344931934683056465911472059375, 428373199020091489751309715625, -135342535632434258609846250, -68275672369741195788750, 2432243140171409675, 1294785139061781]
def W9 : Co := [36773964939500835235906542000000, 116208950944178779049202000000, -13849699419357501850400000, -11388498686398325600000, 232833538853488000, 214734720312960]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,W5,[],W1,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,W8,W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,0,w0,0,0⟩ (support b)+
    dot ⟨w8,w5,0,w1,w2,0⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w9,w8,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h1 h2 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=157395675613978232958720000000000) (β:=71706458138486666496000000000) (by decide) affine (f3.hold z.2.2.2.1)
end I183

namespace I184
def B : Int := 934320
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[280296],[1214616],[934320],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[996608, 31144],[996608, 31144],[716312, 31144],[-280296],[-280296],[]⟩
def Q1 : Co := [9699487360]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1152459, -6141],[1454379, -2061],[934320],[-280296],[-996608, -31144],[-301920, -4080]⟩
def Q2 : Co := [-6989959360]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1566720, -4080],[1868640],[934320],[-520059, 2061],[-1454379, 2061],[-301920, -4080]⟩
def Q3 : Co := [-168177600]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1868640],[1868640],[301920, 4080],[-694688, -27064],[-996608, -31144],[]⟩
def Q4 : Co := [-2541350400]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [2148936, 93432]=true := by decide +kernel
def W0 : Co := [716312, 31144]
def W1 : Co := [218008, -31144]
def W2 : Co := [414392, 27064]
def W5 : Co := [632400, -4080]
def W7 : Co := [301920, 4080]
def W8 : Co := [457771, -33205]
def W9 : Co := [414261, 2061]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W1,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W8 W9),[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w8+w9,0,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h1 h2 h5 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2148936) (β:=93432) (by decide) affine (f1.hold z.2.1)
end I184

namespace I185
def B : Int := 4517120000
def P : Co := [549624064, -737887232, 2676256, 11712, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1355136000],[5872256000],[4517120000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4868860928, -19682048, -140544, -144],[5719431680, -29240480, -87840, -90],[4364295680, -29240480, -87840, -90],[-1355136000],[-2205706752, 9558432, -52704, -54],[-850570752, 9558432, -52704, -54]⟩
def Q1 : Co := [1885634560, 14991360, 23040]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[6518583040, 7965360, -43920, -45],[7369153792, -1593072, 8784, 9],[4517120000],[-1355136000],[-5719431680, 29240480, 87840, 90],[-850570752, 9558432, -52704, -54]⟩
def Q2 : Co := [-3063992320, -13585920, -20880]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[8183669248, 9558432, -52704, -54],[9034240000],[4517120000],[-2852033792, 1593072, -8784, -9],[-7369153792, 1593072, -8784, -9],[-850570752, 9558432, -52704, -54]⟩
def Q3 : Co := [-589178880, 702720, 1080]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[9034240000],[9034240000],[850570752, -9558432, 52704, 54],[-1355136000],[-1355136000],[]⟩
def Q4 : Co := [1767536640, -2108160, -3240]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [10479718400, 45171200]=true := by decide +kernel
def W0 : Co := [3513724928, -19682048, -140544, -144]
def W1 : Co := [152824320, 29240480, 87840, 90]
def W2 : Co := [3513724928, -19682048, -140544, -144]
def W5 : Co := [3666549248, 9558432, -52704, -54]
def W6 : Co := [850570752, -9558432, 52704, 54]
def W7 : Co := [3513724928, -19682048, -140544, -144]
def W8 : Co := [1649722112, 27647408, 96624, 99]
def W9 : Co := [1665086208, 1593072, -8784, -9]
def L0 : Six Co := ⟨(plus (plus W0 W1) W6),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],W0,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W1,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w6,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0,0,w7⟩ (support b)+
    dot ⟨0,w5,0,w1,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h1 h2 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=10479718400) (β:=45171200) (by decide) affine (f2.hold z.2.2.1)
end I185

namespace I186
def B : Int := 1532400
def P : Co := [238275, -837750, -2684, 726, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[459720],[1992120],[1532400],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2374095, -35883, 945, 27],[2374095, -35883, 945, 27],[456720, -146768, 2520, 72],[-459720],[-459720],[]⟩
def Q1 : Co := [5503040, 15360, -1440]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1917375, 110885, -1575, -45],[2374095, -35883, 945, 27],[1065930, -215298, 5670, 162],[-459720],[-916440, 146768, -2520, -72],[-456720, 146768, -2520, -72]⟩
def Q2 : Co := [-170000, 192000, -18000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1998870, 215298, -5670, -162],[3064800],[1532400],[-459720],[-1525650, 215298, -5670, -162],[-1065930, 215298, -5670, -162]⟩
def Q3 : Co := [-7999560, -311040, 29160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[3064800],[3064800],[1065930, -215298, 5670, 162],[-1308165, -179415, 4725, 135],[-2374095, 35883, -945, -27],[]⟩
def Q4 : Co := [2666520, 103680, -9720]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [3524520, 153240]=true := by decide +kernel
def W0 : Co := [456720, -146768, 2520, 72]
def W1 : Co := [609210, -68530, 3150, 90]
def W2 : Co := [1457655, 110885, -1575, -45]
def W3 : Co := [466470, 215298, -5670, -162]
def W5 : Co := [848445, 179415, -4725, -135]
def W7 : Co := [456720, -146768, 2520, 72]
def W8 : Co := [609210, -68530, 3150, 90]
def W9 : Co := [690705, 35883, -945, -27]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,W5,W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,[],(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,[],(plus W7 W8),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w7,w2,w0,0,0⟩ (support b)+
    dot ⟨0,w8,w5,w1,0,w2⟩ (support c)+
    dot ⟨0,0,0,w3,0,w5+w9⟩ (support d)+
    dot ⟨0,0,w9,0,w7+w8,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 0 a d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=3524520) (β:=153240) (by decide) affine (f2.hold z.2.2.1)
end I186

end Pan04
