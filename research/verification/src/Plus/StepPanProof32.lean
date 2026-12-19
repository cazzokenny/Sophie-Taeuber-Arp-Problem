import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I131
def B : Int := 4533506174880000
def P : Co := [-16856576, 78954752, -4776640, -150400, 4640, 152, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[2781208834519168, -133816323580160, 20302981376800, -104141528000, -17270584070, -153259826],[3638509631339072, -105280338332800, 7892247415280, 23514766160, -5816210635, -56719489],[3638509631339072, -105280338332800, 7892247415280, 23514766160, -5816210635, -56719489],[],[],[]⟩
def Q0 : Co := [-102144550894614558823680, 5087111051910091405440, -14957944235124918720, -6241868449911920640, -61029362356524480]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4981157961820032, -597053557979520, 36658096998240, 584072928480, -17002178070, -203720154],[6668091063236736, 324477602363520, 12125423566080, -448248756240, -17404787070, -128029662],[3886882228717568, 458293925943680, -8177557810720, -344107228240, -134203000, 25230164],[-2781208834519168, 133816323580160, -20302981376800, 104141528000, 17270584070, 153259826],[-2781208834519168, 133816323580160, -20302981376800, 104141528000, 17270584070, 153259826],[]⟩
def Q1 : Co := [41228284640952368465920, -75952136957691052277760, 365036372043738158080, 8282338085564175360, -50924894037351680]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[7380079248343296, -921531160343040, 24532673432160, 1032321684720, 402609000, -75690492],[9067012349760000],[4533506174880000],[-2134584888356736, -324477602363520, -12125423566080, 448248756240, 17404787070, 128029662],[-6668091063236736, -324477602363520, -12125423566080, 448248756240, 17404787070, 128029662],[-1686933101416704, -921531160343040, 24532673432160, 1032321684720, 402609000, -75690492]⟩
def Q2 : Co := [-786519478537663857626880, 34831989623277629907840, 2374510127271877615680, 4142889400508451360, -193812562147474080]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2781208834519168, -133816323580160, 20302981376800, -104141528000, -17270584070, -153259826],[6668091063236736, 324477602363520, 12125423566080, -448248756240, -17404787070, -128029662],[4533506174880000],[],[-3638509631339072, 105280338332800, -7892247415280, -23514766160, 5816210635, 56719489],[-857300796819904, -28535985247360, 12410733961520, -127656294160, -11454373435, -96540337]⟩
def Q3 : Co := [21512258259307294641920, -14581128171621472940160, 60587490740592188480, 7277160710607442560, 54663750601855520]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[9067012349760000],[9067012349760000],[1686933101416704, 921531160343040, -24532673432160, -1032321684720, -402609000, 75690492],[-4981157961820032, 597053557979520, -36658096998240, -584072928480, 17002178070, 203720154],[-4981157961820032, 597053557979520, -36658096998240, -584072928480, 17002178070, 203720154],[]⟩
def Q4 : Co := [825923486532018753342720, 50614164454124803904640, -2785176045821083043520, -13460519746768148640, 251103067939494720]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [9973713584736000, 453350617488000]=true := by decide +kernel
def W0 : Co := [857300796819904, 28535985247360, -12410733961520, 127656294160, 11454373435, 96540337]
def W2 : Co := [2199949127300864, -463237234399360, 16355115621440, 688214456480, 268406000, -50460328]
def W3 : Co := [2781208834519168, -133816323580160, 20302981376800, -104141528000, -17270584070, -153259826]
def W4 : Co := [3029581431897664, 429757940696320, 4233176150800, -471763522400, -11588576435, -71310173]
def W5 : Co := [646623946162432, -458293925943680, 8177557810720, 344107228240, 134203000, -25230164]
def W7 : Co := [1686933101416704, 921531160343040, -24532673432160, -1032321684720, -402609000, 75690492]
def W8 : Co := [2398921286523264, -324477602363520, -12125423566080, 448248756240, 17404787070, 128029662]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W2,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],(plus W2 W5),W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W5,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,w2,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,0,w2+w5,w8⟩ (support c)+
    dot ⟨w4,w5,0,0,w3,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=9973713584736000) (β:=453350617488000) (by decide) affine (f1.hold z.2.1)
end I131

namespace I132
def B : Int := 2040
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1292, -68],[1621, -19],[1621, -19],[],[],[]⟩
def Q0 : Co := [-20400]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2856],[2856],[1564, 68],[-1292, 68],[-1292, 68],[]⟩
def Q1 : Co := [46240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[3060],[4080],[2040],[-816],[-2856],[-1020]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1292, -68],[2856],[2040],[],[-1621, 19],[-329, -49]⟩
def Q3 : Co := [-25840]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4080],[4080],[1020],[-1836],[-2856],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [4692, 204]=true := by decide +kernel
def W0 : Co := [329, 49]
def W2 : Co := [544, 68]
def W3 : Co := [1292, -68]
def W4 : Co := [1235, 19]
def W5 : Co := [476, -68]
def W7 : Co := [1020]
def W8 : Co := [1224]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],(plus W2 W5),W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W5,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,0,w2+w5,w8⟩ (support c)+
    dot ⟨w4,w5,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,w8,0,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=4692) (β:=204) (by decide) affine (f1.hold z.2.1)
end I132

namespace I133
def B : Int := 37324903096800000000
def P : Co := [-1212591796875, 1637255156250, -50505115625, 77597500, 1077075, 1930, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[19667772296062734375, -110944569129928125, 68347166173750, 2245541932950, 4267545555, 2259031],[40899850040717578125, 33301283098265625, 80945531331250, -846824058750, -1348587375, -598475],[21232077744654843750, 144245852228193750, 12598365157500, -3092365991700, -5616132930, -2857506],[],[],[]⟩
def Q0 : Co := [5885688859186229357625000, 6727119193490953500000, -128806541794600914000, -248460595377453600, -129103892733720]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[38309814377668828125, 2182183337573128125, -6031596033558750, -51857286301350, -83174534415, -39976743],[55176181052482265625, 402993293826290625, 18897547736250, -4638548987550, -8424199395, -4286259],[21232077744654843750, 144245852228193750, 12598365157500, -3092365991700, -5616132930, -2857506],[-19667772296062734375, 110944569129928125, -68347166173750, -2245541932950, -4267545555, -2259031],[-19667772296062734375, 110944569129928125, -68347166173750, -2245541932950, -4267545555, -2259031],[]⟩
def Q1 : Co := [522268865980087902490125000, -3717197651301448279500000, -20023019226625862994000, -28197763418838885600, -12445695778008120]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[57783439518786562500, 1779190043746837500, -6050493581295000, -47218737313800, -74750335020, -35690484],[74649806193600000000],[37324903096800000000],[-17851277955682265625, -402993293826290625, -18897547736250, 4638548987550, 8424199395, 4286259],[-55176181052482265625, -402993293826290625, -18897547736250, 4638548987550, 8424199395, 4286259],[-16866366674813437500, 1779190043746837500, -6050493581295000, -47218737313800, -74750335020, -35690484]⟩
def Q2 : Co := [322328555880825257835750000, -262618980096033265500000, -4081291053039495144000, -6516284790239805600, -3059573165187120]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[33944103307827421875, 258747441598096875, 6299182578750, -1546182995850, -2808066465, -1428753],[55176181052482265625, 402993293826290625, 18897547736250, -4638548987550, -8424199395, -4286259],[37324903096800000000],[],[-21232077744654843750, -144245852228193750, -12598365157500, 3092365991700, 5616132930, 2857506],[-21232077744654843750, -144245852228193750, -12598365157500, 3092365991700, 5616132930, 2857506]⟩
def Q3 : Co := [19421292441053759235750000, 14447955811402152000000, -177769103458328964000, -326743196925513600, -163306810800720]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[74649806193600000000],[74649806193600000000],[16866366674813437500, -1779190043746837500, 6050493581295000, 47218737313800, 74750335020, 35690484],[-38309814377668828125, -2182183337573128125, 6031596033558750, 51857286301350, 83174534415, 39976743],[-38309814377668828125, -2182183337573128125, 6031596033558750, 51857286301350, 83174534415, 39976743],[]⟩
def Q4 : Co := [-869904403161153148919250000, 3958641556392588439500000, 24410885924918288016000, 35289252001381658400, 15797679646729680]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [83981031967800000000, 373249030968000000]=true := by decide +kernel
def W0 : Co := [21232077744654843750, 144245852228193750, 12598365157500, -3092365991700, -5616132930, -2857506]
def W2 : Co := [4365711069841406250, 1923435895975031250, -6037895216137500, -50311103305500, -80366467950, -38547990]
def W3 : Co := [19667772296062734375, -110944569129928125, 68347166173750, 2245541932950, 4267545555, 2259031]
def W4 : Co := [14276331011764687500, 369692010728025000, -62047983595000, -3791724928800, -7075612020, -3687784]
def W5 : Co := [16092825352145156250, -144245852228193750, -12598365157500, 3092365991700, 5616132930, 2857506]
def W7 : Co := [16866366674813437500, -1779190043746837500, 6050493581295000, 47218737313800, 74750335020, 35690484]
def W8 : Co := [19473625141117734375, -402993293826290625, -18897547736250, 4638548987550, 8424199395, 4286259]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],(plus W2 W5),W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w7,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,0,w2+w5,w8⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3+w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=83981031967800000000) (β:=373249030968000000) (by decide) affine (f3.hold z.2.2.2.1)
end I133

namespace I134
def B : Int := 15120000
def P : Co := [-93905757, 95004332, -530062, -148, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[9072000],[16632000],[7560000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[15338754, 777502, -1258, -6],[22646223, -313151, 629, 3],[13574223, -313151, 629, 3],[-9072000],[-9072000],[]⟩
def Q1 : Co := [671760, -112480, -240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[22932531, 1090653, -1887, -9],[30240000],[15120000],[-9072000],[-22646223, 313151, -629, -3],[-7307469, 1090653, -1887, -9]⟩
def Q2 : Co := [2226150, 70300, 150]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[9072000],[24192000],[15120000],[],[-7560000],[-7560000]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[30240000],[30240000],[7307469, -1090653, 1887, 9],[-15338754, -777502, 1258, 6],[-15338754, -777502, 1258, 6],[]⟩
def Q4 : Co := [-2897910, 42180, 90]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [33415200, 151200]=true := by decide +kernel
def W0 : Co := [7560000]
def W2 : Co := [6266754, 777502, -1258, -6]
def W3 : Co := [9072000]
def W4 : Co := [6014223, -313151, 629, 3]
def W5 : Co := [1545777, 313151, -629, -3]
def W7 : Co := [7307469, -1090653, 1887, 9]
def W8 : Co := [7593777, 313151, -629, -3]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,W2,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),[],[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w7,w2,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,w2,w8⟩ (support c)+
    dot ⟨w4+w5,0,0,0,0,w3⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=33415200) (β:=151200) (by decide) affine (f1.hold z.2.1)
end I134

end Pan04
