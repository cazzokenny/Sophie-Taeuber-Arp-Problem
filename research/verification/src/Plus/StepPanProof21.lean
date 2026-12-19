import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I85
def B : Int := 123300000
def P : Co := [-167020799, 193960604, 1233606, 2204, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[39067376, 261753, 1878, 1],[140494872, -2018259, -5634, -3],[123300000],[],[],[]⟩
def Q0 : Co := [-2028160, -248320, -160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[110970000],[140494872, -2018259, -5634, -3],[101427496, -2280012, -7512, -4],[-39067376, -261753, -1878, -1],[-39067376, -261753, -1878, -1],[]⟩
def Q1 : Co := [-17607680, 108640, 70]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[204745128, 2018259, 5634, 3],[204745128, 2018259, 5634, 3],[93775128, 2018259, 5634, 3],[-110970000],[-110970000],[]⟩
def Q2 : Co := [19635840, 139680, 90]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[110970000],[234270000],[123300000],[-17194872, 2018259, 5634, 3],[-140494872, 2018259, 5634, 3],[-29524872, 2018259, 5634, 3]⟩
def Q3 : Co := [19635840, 139680, 90]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[246600000],[246600000],[123300000],[-110970000],[-204745128, -2018259, -5634, -3],[]⟩
def Q4 : Co := [-19635840, -139680, -90]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H1) (per H2)) [556083000, 1233000]=true := by decide +kernel
def W0 : Co := [101427496, -2280012, -7512, -4]
def W2 : Co := [29524872, -2018259, -5634, -3]
def W3 : Co := [21872504, 2280012, 7512, 4]
def W4 : Co := [71902624, -261753, -1878, -1]
def W5 : Co := [64250256, 4036518, 11268, 6]
def W8 : Co := [93775128, 2018259, 5634, 3]
def W9 : Co := [29524872, -2018259, -5634, -3]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W5 W9),[],[],[],(plus W3 W4),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,w8,0,w2+w5,0,0⟩ (support c)+
    dot ⟨w5+w9,0,0,0,w3+w4,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=556083000) (β:=1233000) (by decide) affine ((f1.hold z.2.1).add (f2.hold z.2.2.1))
end I85

namespace I86
def B : Int := 524000
def P : Co := [78144, -92912, 392, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[182640, -20, 5],[540752, 3116, 7],[524000],[],[],[]⟩
def Q0 : Co := [-109760, -40]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[411408, -536, 3],[769520, 2600, 5],[358112, 3136, 2],[-182640, 20, -5],[-182640, 20, -5],[]⟩
def Q1 : Co := [-114720, -80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[640176, -1052, 1],[998288, 2084, 3],[358112, 3136, 2],[-411408, 536, -3],[-411408, 536, -3],[]⟩
def Q2 : Co := [-114720, -80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[689888, -3136, -2],[1048000],[524000],[-16752, -3116, -7],[-540752, -3116, -7],[-358112, -3136, -2]⟩
def Q3 : Co := [453920, 280]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1048000],[1048000],[358112, 3136, 2],[-640176, 1052, -1],[-640176, 1052, -1],[]⟩
def Q4 : Co := [-114720, -80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1173760, 5240]=true := by decide +kernel
def W0 : Co := [358112, 3136, 2]
def W2 : Co := [358112, 3136, 2]
def W3 : Co := [165888, -3136, -2]
def W4 : Co := [228768, -516, -2]
def W5 : Co := [228768, -516, -2]
def W8 : Co := [358112, 3136, 2]
def W9 : Co := [49712, -2084, -3]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus (plus W4 W5) W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,0,0,w3,w4+w5+w9⟩ (support d)+
    dot ⟨0,0,w9,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=1173760) (β:=5240) (by decide) affine (f1.hold z.2.1)
end I86

namespace I87
def B : Int := 5896944000000000000
def P : Co := [10343202735126769, -12953445204167142, -144942847999185, 49591077740, 62110335, 14298, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[2210328281539440343, -196000103873499095, 48003261213270, 85901389090, 22220515, 1701],[6158179837143321041, -54419008555935265, 20160933914490, 23934342830, 5488805, 387],[5896944000000000000],[],[],[]⟩
def Q0 : Co := [1358412622671818018840, -78930604076130080, -598365101646640, -192840642720, -17265960]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4746872928425646779, -154263585135260035, 36642562025310, 67595433770, 17602295, 1353],[8694724484029527477, -12682489817696205, 8800234726530, 5628387510, 870585, 39],[3947851555603880698, 141581095317563830, -27842327298780, -61967046260, -16731710, -1314],[-2210328281539440343, 196000103873499095, -48003261213270, -85901389090, -22220515, -1701],[-2210328281539440343, 196000103873499095, -48003261213270, -85901389090, -22220515, -1701],[]⟩
def Q1 : Co := [-808807179717853761760, 105142855811917120, 359043561080960, 107058022080, 9145440]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10267501817749137620, -148070440529361300, 33709150449800, 65719304600, 17312100, 1340],[11793888000000000000],[3947851555603880698, 141581095317563830, -27842327298780, -61967046260, -16731710, -1314],[-4746872928425646779, 154263585135260035, -36642562025310, -67595433770, -17602295, -1353],[-6273259110676509159, 6193144605898735, -2933411575510, -1876129170, -290195, -13],[-1526386182250862380, -148070440529361300, 33709150449800, 65719304600, 17312100, 1340]⟩
def Q2 : Co := [7888960158682204080, -10820731381776960, -3933246627680, -410296640, -13520]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[7846036444396119302, -141581095317563830, 27842327298780, 61967046260, 16731710, 1314],[11793888000000000000],[5896944000000000000],[-261235837143321041, 54419008555935265, -20160933914490, -23934342830, -5488805, -387],[-6158179837143321041, 54419008555935265, -20160933914490, -23934342830, -5488805, -387],[-3947851555603880698, -141581095317563830, 27842327298780, 61967046260, 16731710, 1314]⟩
def Q3 : Co := [1068008916481743266440, -236497963359621280, -478765581596240, -128333423520, -10170360]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[11793888000000000000],[11793888000000000000],[1526386182250862380, 148070440529361300, -33709150449800, -65719304600, -17312100, -1340],[-4746872928425646779, 154263585135260035, -36642562025310, -67595433770, -17602295, -1353],[-4746872928425646779, 154263585135260035, -36642562025310, -67595433770, -17602295, -1353],[]⟩
def Q4 : Co := [-1625503319594389727600, 221106443005611200, 722020368789600, 214526340800, 18304400]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [13462723152000000000, 5896944000000000]=true := by decide +kernel
def W0 : Co := [3947851555603880698, 141581095317563830, -27842327298780, -61967046260, -16731710, -1314]
def W2 : Co := [2421465373353018318, -6489345211797470, 5866823151020, 3752258340, 580390, 26]
def W3 : Co := [1949092444396119302, -141581095317563830, 27842327298780, 61967046260, 16731710, 1314]
def W4 : Co := [2536544646886206436, 41736518738239060, -11360699187960, -18305955320, -4618220, -348]
def W5 : Co := [3099163515970472523, 12682489817696205, -8800234726530, -5628387510, -870585, -39]
def W7 : Co := [1526386182250862380, 148070440529361300, -33709150449800, -65719304600, -17312100, -1340]
def W8 : Co := [5520628889323490841, 6193144605898735, -2933411575510, -1876129170, -290195, -13]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W7),[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2+w7,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w2,0,w8⟩ (support c)+
    dot ⟨0,0,0,0,w3,w4+w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=13462723152000000000) (β:=5896944000000000) (by decide) affine (f2.hold z.2.2.1)
end I87

namespace I88
def B : Int := 571202073900000000
def P : Co := [-151800000000, 813572000000, -23542740000, 22657000, 661400, 1530, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[188923844520000000, 54152228979000000, -147765465905000, -1649112482000, -3137096350, -1773385],[589832361720000000, 13342413348000000, 3765511515000, -348623484000, -913669950, -634845],[571202073900000000],[],[],[]⟩
def Q0 : Co := [588642779457342000000000, -4881775837259880000000, -23357662302296400000, -30796215895640000, -12962733316000]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[535617015210000000, 49386465713700000, -149271670511000, -1509663088400, -2771628370, -1519447],[936525532410000000, 8576650082700000, 2259306909000, -209174090400, -548201970, -380907],[400908517200000000, -40809815631000000, 151530977420000, 1300488998000, 2223426400, 1138540],[-188923844520000000, -54152228979000000, 147765465905000, 1649112482000, 3137096350, 1773385],[-308203251120000000, -5720639713200000, -2259306909000, 209174090400, 548201970, 380907],[-119279406600000000, 48431589265800000, -150024772814000, -1439938391600, -2588894380, -1392478]⟩
def Q1 : Co := [31970152276631100000000, 34497813767929200000, -574091587264752000, -1739022376183200, -1289690156880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1023124741200000000, 48431589265800000, -150024772814000, -1439938391600, -2588894380, -1392478],[1142404147800000000],[400908517200000000, -40809815631000000, 151530977420000, 1300488998000, 2223426400, 1138540],[-535617015210000000, -49386465713700000, 149271670511000, 1509663088400, 2771628370, 1519447],[-654896421810000000, -954876447900000, -753102303000, 69724696800, 182733990, 126969],[-119279406600000000, 48431589265800000, -150024772814000, -1439938391600, -2588894380, -1392478]⟩
def Q2 : Co := [31970152276631100000000, 34497813767929200000, -574091587264752000, -1739022376183200, -1289690156880]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[741495630600000000, 40809815631000000, -151530977420000, -1300488998000, -2223426400, -1138540],[1142404147800000000],[571202073900000000],[-18630287820000000, -13342413348000000, -3765511515000, 348623484000, 913669950, 634845],[-589832361720000000, -13342413348000000, -3765511515000, 348623484000, 913669950, 634845],[-400908517200000000, 40809815631000000, -151530977420000, -1300488998000, -2223426400, -1138540]⟩
def Q3 : Co := [498304082300865300000000, -1042588477037970000000, -14334408017825400000, -26918047710840000, -14455928526000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1142404147800000000],[1142404147800000000],[119279406600000000, -48431589265800000, 150024772814000, 1439938391600, 2588894380, 1392478],[-188923844520000000, -54152228979000000, 147765465905000, 1649112482000, 3137096350, 1773385],[-188923844520000000, -54152228979000000, 147765465905000, 1649112482000, 3137096350, 1773385],[]⟩
def Q4 : Co := [-1150887166311469500000000, 5855368686761991600000, 38840253494651304000, 61192308358846400, 29998042155760]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1256644562580000000, 5712020739000000]=true := by decide +kernel
def W0 : Co := [281629110600000000, 7621773634800000, 1506204606000, -139449393600, -365467980, -253938]
def W2 : Co := [281629110600000000, 7621773634800000, 1506204606000, -139449393600, -365467980, -253938]
def W3 : Co := [170293556700000000, 40809815631000000, -151530977420000, -1300488998000, -2223426400, -1138540]
def W4 : Co := [346693170690000000, -4765763265300000, -1506204606000, 139449393600, 365467980, 253938]
def W5 : Co := [205878615390000000, -8576650082700000, -2259306909000, 209174090400, 548201970, 380907]
def W6 : Co := [119279406600000000, -48431589265800000, 150024772814000, 1439938391600, 2588894380, 1392478]
def W7 : Co := [346693170690000000, -4765763265300000, -1506204606000, 139449393600, 365467980, 253938]
def W8 : Co := [487507725990000000, -954876447900000, -753102303000, 69724696800, 182733990, 126969]
def L0 : Six Co := ⟨(plus W0 W6),W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w6,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,w7⟩ (support b)+
    dot ⟨0,0,w5,w2,0,w8⟩ (support c)+
    dot ⟨0,0,0,0,w3,w4+w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=1256644562580000000) (β:=5712020739000000) (by decide) affine (f1.hold z.2.1)
end I88

end Pan04
