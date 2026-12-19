import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I211
def B : Int := 6311520000
def P : Co := [-122059375, 169423500, -7299450, 19980, 81]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[4773077375, 318645375, -957195, -3699],[4773077375, 318645375, -957195, -3699],[3269852250, 870275250, -2591730, -9882],[],[],[]⟩
def Q0 : Co := [276798810000, -873633600, -3030480]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[8919261125, -520072275, 1634535, 6183],[9974454875, 172873275, -584055, -2079],[3269852250, 870275250, -2591730, -9882],[-1503225125, 551629875, -1634535, -6183],[-4773077375, -318645375, 957195, 3699],[-1055193750, -692945550, 2218590, 8262]⟩
def Q1 : Co := [70672248000, -138672000, -648000]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[11567846250, -692945550, 2218590, 8262],[12623040000],[6311520000],[-3662934875, -172873275, 584055, 2079],[-9974454875, -172873275, 584055, 2079],[-1055193750, -692945550, 2218590, 8262]⟩
def Q2 : Co := [-322997247000, 1284195600, 4241160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[6704602625, -697401975, 2007675, 7803],[9974454875, 172873275, -584055, -2079],[6311520000],[],[-3269852250, -870275250, 2591730, 9882],[-3269852250, -870275250, 2591730, 9882]⟩
def Q3 : Co := [-625386918000, 1845763200, 6983280]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[12623040000],[12623040000],[1055193750, 692945550, -2218590, -8262],[-3717883625, 374300175, -1261395, -4563],[-4773077375, -318645375, 957195, 3699],[]⟩
def Q4 : Co := [600913107000, -2117653200, -7545960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [14832072000, 63115200]=true := by decide +kernel
def W0 : Co := [2214658500, 177329700, -373140, -1620]
def W2 : Co := [2214658500, 177329700, -373140, -1620]
def W3 : Co := [1503225125, -551629875, 1634535, 6183]
def W4 : Co := [5201377500, -145772100, 373140, 1620]
def W5 : Co := [3041667750, -870275250, 2591730, 9882]
def W6 : Co := [1055193750, 692945550, -2218590, -8262]
def W7 : Co := [5201377500, -145772100, 373140, 1620]
def W8 : Co := [2648585125, -172873275, 584055, 2079]
def L0 : Six Co := ⟨[],(plus W0 W6),W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,[],W0,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],(plus W2 W5),W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w0+w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,0,w0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w2+w5,w8⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,w7+w8,0,w6,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=14832072000) (β:=63115200) (by decide) affine (f1.hold z.2.1)
end I211

namespace I212
def B : Int := 4587090600000000
def P : Co := [269992942142464, -334948523687424, 470425622544, -200204784, 23409]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[3588741562266624, -44137083463488, 33175109952, -4775436],[3588741562266624, -44137083463488, 33175109952, -4775436],[3588741562266624, -44137083463488, 33175109952, -4775436],[],[],[]⟩
def Q0 : Co := [9416020106211840, -52037225694720, 9741889440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[5623157621828096, -8870688343152, 6667546608, -959769],[7643939300915712, 22024974429456, -20002639824, 2879307],[2020781679087616, 30895662772608, -26670186432, 3839076],[-1567959883179008, 75032746236096, -59845296384, 8614512],[-3588741562266624, 44137083463488, -33175109952, 4775436],[]⟩
def Q1 : Co := [-11817349923673600, -100483262611200, 18811472400]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[5623157621828096, -8870688343152, 6667546608, -959769],[9001578353016320, -20554033965840, 15449193360, -2223855],[3378420731188224, -11683345622688, 8781646752, -1264086],[-210320831078400, 32453737840800, -24393463200, 3511350],[-3588741562266624, 44137083463488, -33175109952, 4775436],[-2020781679087616, -30895662772608, 26670186432, -3839076]⟩
def Q2 : Co := [8494048709716480, 118849342268160, -22249786320]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[5795760468811776, 11683345622688, -8781646752, 1264086],[9174181200000000],[4587090600000000],[],[-3588741562266624, 44137083463488, -33175109952, 4775436],[-3378420731188224, 11683345622688, -8781646752, 1264086]⟩
def Q3 : Co := [-4431068285276160, 24488106209280, -4584418560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[9174181200000000],[9174181200000000],[3378420731188224, -11683345622688, 8781646752, -1264086],[-5623157621828096, 8870688343152, -6667546608, 959769],[-5623157621828096, 8870688343152, -6667546608, 959769],[]⟩
def Q4 : Co := [-1661650606978560, 9183039828480, -1719156960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [12183312633600000, 4587090600000]=true := by decide +kernel
def W0 : Co := [2020781679087616, 30895662772608, -26670186432, 3839076]
def W1 : Co := [1357639052100608, -42579008395296, 35451833184, -5103162]
def W2 : Co := [4055197738649088, 66162057892944, -53177749776, 7654743]
def W3 : Co := [210320831078400, -32453737840800, 24393463200, -3511350]
def W5 : Co := [5412836790749696, 23583049497648, -17725916592, 2551581]
def W7 : Co := [2020781679087616, 30895662772608, -26670186432, 3839076]
def W8 : Co := [1357639052100608, -42579008395296, 35451833184, -5103162]
def W9 : Co := [172602846983680, 20554033965840, -15449193360, 2223855]
def L0 : Six Co := ⟨[],(plus (plus W0 W1) W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,[],W0,[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,[],W1,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,(plus W7 W8),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w0+w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,0,w0,0⟩ (support b)+
    dot ⟨w8,0,w5,0,w1,w2⟩ (support c)+
    dot ⟨0,0,0,0,w3,w5+w9⟩ (support d)+
    dot ⟨0,0,w9,w7+w8,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=12183312633600000) (β:=4587090600000) (by decide) affine (f2.hold z.2.2.1)
end I212

namespace I213
def B : Int := 2200
def P : Co := [800, -1720, 17]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1720, -34],[1720, -34],[1720, -34],[],[],[]⟩
def Q0 : Co := [680]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2520, -14],[3600, -20],[1080, -6],[-640, 28],[-1720, 34],[]⟩
def Q1 : Co := [-120]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[3320, 6],[4400],[1620, -9],[-100, 25],[-1720, 34],[-1080, 6]⟩
def Q2 : Co := [-120]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2780, 9],[4400],[2200],[],[-1720, 34],[-1620, 9]⟩
def Q3 : Co := [-320]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4400],[4400],[1080, -6],[-2520, 14],[-2520, 14],[]⟩
def Q4 : Co := [-120]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [4840, 22]=true := by decide +kernel
def W0 : Co := [1080, -6]
def W1 : Co := [540, -3]
def W2 : Co := [1880, 14]
def W3 : Co := [100, -25]
def W5 : Co := [2680, 34]
def W7 : Co := [1080, -6]
def W8 : Co := [800, 20]
def L0 : Six Co := ⟨[],(plus (plus W0 W1) W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,[],W0,[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W1,(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w0+w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,0,w0,0⟩ (support b)+
    dot ⟨0,0,w5,0,w1,w2+w8⟩ (support c)+
    dot ⟨0,0,0,0,w3,w5⟩ (support d)+
    dot ⟨0,0,w8,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h7 h8
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W7) (val t W8)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=4840) (β:=22) (by decide) affine (f1.hold z.2.1)
end I213

namespace I214
def B : Int := 24504783700000
def P : Co := [1393145792, -1833582464, -25109792, 65744, 147]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 17 := by decide +kernel
def H0 : Six Co := ⟨[14775965762944, -803858642136, 1266582128, 3695727],[19997403393344, -266252308736, 245144928, 715302],[19997403393344, -266252308736, 245144928, 715302],[],[],[]⟩
def Q0 : Co := [88591424591530080, -135644556699680, -569474573430]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[43788129769600, -537606333400, 1021437200, 2980425],[49009567400000],[11496162151744, 393877943164, -776292272, -2265123],[-8501241241600, 660130251900, -1021437200, -2980425],[-19997403393344, 266252308736, -245144928, -715302],[-5221437630400, -537606333400, 1021437200, 2980425]⟩
def Q1 : Co := [27247825253919840, -16581338000640, -69613190640]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[37513405248256, -393877943164, 776292272, 2265123],[49009567400000],[17770886673088, 250149552928, -531147344, -1549821],[-2226516720256, 516401861664, -776292272, -2265123],[-19997403393344, 266252308736, -245144928, -715302],[-11496162151744, -393877943164, 776292272, 2265123]⟩
def Q2 : Co := [27247825253919840, -16581338000640, -69613190640]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[31238680726912, -250149552928, 531147344, 1549821],[49009567400000],[24504783700000],[],[-19997403393344, 266252308736, -245144928, -715302],[-17770886673088, -250149552928, 531147344, 1549821]⟩
def Q3 : Co := [72660867343786240, -44216901335040, -185635175040]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[49009567400000],[49009567400000],[5221437630400, 537606333400, -1021437200, -2980425],[-14775965762944, 803858642136, -1266582128, -3695727],[-14775965762944, 803858642136, -1266582128, -3695727],[]⟩
def Q4 : Co := [-215747942443156000, 213024134036000, 894336129750]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [70573777056000, 245047837000]=true := by decide +kernel
def W0 : Co := [6274724521344, -143728390236, 245144928, 715302]
def W1 : Co := [6274724521344, -143728390236, 245144928, 715302]
def W2 : Co := [29012164006656, 266252308736, -245144928, -715302]
def W3 : Co := [2226516720256, -516401861664, 776292272, 2265123]
def W5 : Co := [29012164006656, 266252308736, -245144928, -715302]
def W6 : Co := [5221437630400, 537606333400, -1021437200, -2980425]
def W7 : Co := [29012164006656, 266252308736, -245144928, -715302]
def L0 : Six Co := ⟨W6,(plus (plus W0 W1) W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,[],W0,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W1,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) :
    dot ⟨w6,w0+w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,0,w0,w7⟩ (support b)+
    dot ⟨0,0,w5,0,w1,w2⟩ (support c)+
    dot ⟨0,0,0,0,w3,w5⟩ (support d)+
    dot ⟨0,0,w7,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h6 h7
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W6) (val t W7)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=70573777056000) (β:=245047837000) (by decide) affine (f1.hold z.2.1)
end I214

end Pan04
