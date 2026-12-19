import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I0
def B : Int := 1361666
def P : Co := [7052, -7401, 219, 5]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[453600, -9129, -180],[1149687, 30978, 545],[696087, 40107, 725],[],[],[]⟩
def Q0 : Co := [-55228818, -887400]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1201470],[1266691, -7975, 435],[696087, 40107, 725],[-453600, 9129, 180],[-453600, 9129, 180],[]⟩
def Q1 : Co := [-27064714, 601460]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1201470],[2072630, 8033, 290],[871160, 8033, 290],[-570604, 48082, 290],[-1266691, 7975, -435],[-65221, 7975, -435]⟩
def Q2 : Co := [-85610436, -571880]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[570604, -48082, -290],[1932270, -48082, -290],[1361666],[],[-696087, -40107, -725],[-696087, -40107, -725]⟩
def Q3 : Co := [253514404, 1429700]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1201470],[2563136],[1361666],[-570604, 48082, 290],[-1441764, 40049],[-871160, -8033, -290]⟩
def Q4 : Co := [-85610436, -571880]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [2242744, 80098]=true := by decide +kernel
def W0 : Co := [696087, 40107, 725]
def W2 : Co := [630866, 48082, 290]
def W3 : Co := [453600, -9129, -180]
def W4 : Co := [117004, -38953, -110]
def W5 : Co := [175073, -32074, -435]
def W8 : Co := [630866, 48082, 290]
def W9 : Co := [490506, -8033, -290]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W5 W9),[],[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,w2,0⟩ (support c)+
    dot ⟨w5+w9,0,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,0,w9,0,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=2242744) (β:=80098) (by decide) affine (f2.hold z.2.2.1)
end I0

namespace I2
def B : Int := 16796000
def P : Co := [38787, -39549, 537, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[4552020, -262200, -380],[14089830, -343900, -570],[14089830, -343900, -570],[],[],[]⟩
def Q0 : Co := [3500544800, 4909600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[14454915, -171950, -285],[14454915, -171950, -285],[9537810, -81700, -190],[-4552020, 262200, 380],[-4552020, 262200, 380],[]⟩
def Q1 : Co := [-715574200, -1227400]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[14820000],[24357810, -81700, -190],[9537810, -81700, -190],[-4917105, 90250, 95],[-14454915, 171950, 285],[]⟩
def Q2 : Co := [-715574200, -1227400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[7994964, 42360, 84],[24790964, 42360, 84],[16796000],[],[-14089830, 343900, 570],[-9537810, 81700, 190]⟩
def Q3 : Co := [-1853813280, -1912160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[14820000],[31616000],[16796000],[-7994964, -42360, -84],[-17532774, 39340, 106],[-9537810, 81700, 190]⟩
def Q4 : Co := [-215583120, -542640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [29343600, 98800]=true := by decide +kernel
def W0 : Co := [9537810, -81700, -190]
def W2 : Co := [9537810, -81700, -190]
def W3 : Co := [4552020, -262200, -380]
def W4 : Co := [365085, 171950, 285]
def W5 : Co := [3077859, 132610, 179]
def W8 : Co := [6825036, -42360, -84]
def W9 : Co := [7258190, 81700, 190]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,w3,w4+w5⟩ (support d)+
    dot ⟨0,0,0,w9,0,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=29343600) (β:=98800) (by decide) affine (f1.hold z.2.1)
end I2

namespace I3
def B : Int := 16796000
def P : Co := [38787, -39549, 537, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[4552020, -262200, -380],[14089830, -343900, -570],[14089830, -343900, -570],[],[],[]⟩
def Q0 : Co := [3500544800, 4909600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[14454915, -171950, -285],[14454915, -171950, -285],[9537810, -81700, -190],[-4552020, 262200, 380],[-4552020, 262200, 380],[]⟩
def Q1 : Co := [-715574200, -1227400]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[14820000],[24357810, -81700, -190],[9537810, -81700, -190],[-4917105, 90250, 95],[-14454915, 171950, 285],[]⟩
def Q2 : Co := [-715574200, -1227400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[11624059, 83210, 179],[21161869, 1510, -11],[16796000],[],[-14089830, 343900, 570],[-9537810, 81700, 190]⟩
def Q3 : Co := [-1853813280, -1912160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[14820000],[31616000],[16796000],[-4365869, -1510, 11],[-21161869, -1510, 11],[-9537810, 81700, 190]⟩
def Q4 : Co := [-215583120, -542640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [29343600, 98800]=true := by decide +kernel
def W0 : Co := [9537810, -81700, -190]
def W2 : Co := [9537810, -81700, -190]
def W3 : Co := [4552020, -262200, -380]
def W4 : Co := [365085, 171950, 285]
def W5 : Co := [6706954, 173460, 274]
def W8 : Co := [3195941, -83210, -179]
def W9 : Co := [7258190, 81700, 190]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w2,0⟩ (support c)+
    dot ⟨0,w9,0,0,w3,w4+w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=29343600) (β:=98800) (by decide) affine (f1.hold z.2.1)
end I3

namespace I4
def B : Int := 84873789289331045983722000000000
def P : Co := [144476918031757312, -257243349427736064, 6387730722385920, -10890233694720, 1237236480, 1003746, 83]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 19 := by decide +kernel
def H0 : Six Co := ⟨[25455187995068567602468514676736, -2278232055694870032845472154880, 4438077537560965384954460800, -547666813961341460328560, -417267372615455103080, -34250932497193472],[66402079758942684578276679312896, -2993199086649138391807403399680, 5476371166447767781334604800, -643503300442300258230160, -507894343222194427630, -41851750123858417],[66402079758942684578276679312896, -2993199086649138391807403399680, 5476371166447767781334604800, -643503300442300258230160, -507894343222194427630, -41851750123858417],[],[],[]⟩
def Q0 : Co := [22374782520972858678093357214907016656957062656, -45134369845593330345995315298509066869964928, 5562798357314039416755001176304810153824, 4229768635960122572569033030960996848, 346922186954374246060391697447936]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[74888637608233275867990000000000],[76051577126064572902199090781696, -448950521934756555608622746880, 622976177332081437828086400, -57501891888575278740960, -54376182364043594730, -4560490575998967],[40946891763874116975808164636160, -714967030954268358961931244800, 1038293628886802396380144000, -95836486480958797901600, -90626970606739324550, -7600817626664945],[-25455187995068567602468514676736, 2278232055694870032845472154880, -4438077537560965384954460800, 547666813961341460328560, 417267372615455103080, 34250932497193472],[-25455187995068567602468514676736, 2278232055694870032845472154880, -4438077537560965384954460800, 547666813961341460328560, 417267372615455103080, 34250932497193472],[]⟩
def Q1 : Co := [-9048929455964458984709292945301864957133600256, 14683680108474648875466713087591688863440128, -1478125009322838033234936916958749278624, -1303320728283558752949150751913161848, -108536555605109504143517533156236]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[74888637608233275867990000000000],[127852990073325152362355313854464, -290979388222256228642638497920, 415317451554720958552057600, -38334594592383519160640, -36250788242695729820, -3040327050665978],[52964352465091876494365313854464, -290979388222256228642638497920, 415317451554720958552057600, -38334594592383519160640, -36250788242695729820, -3040327050665978],[-35104685362190455926390926145536, -266016509019511803353308497920, 415317451554720958552057600, -38334594592383519160640, -36250788242695729820, -3040327050665978],[-76051577126064572902199090781696, 448950521934756555608622746880, -622976177332081437828086400, 57501891888575278740960, 54376182364043594730, 4560490575998967],[-1162939517831297034209090781696, 448950521934756555608622746880, -622976177332081437828086400, 57501891888575278740960, 54376182364043594730, 4560490575998967]⟩
def Q2 : Co := [-407824883844034684678090934063611574982671872, 536045439521962700195225578428553408423936, -39152168971794842589818687949743666688, -44504271577782858772750575982306576, -3786530259643176724412206116632]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[35104685362190455926390926145536, 266016509019511803353308497920, -415317451554720958552057600, 38334594592383519160640, 36250788242695729820, 3040327050665978],[119978474651521501910112926145536, 266016509019511803353308497920, -415317451554720958552057600, 38334594592383519160640, 36250788242695729820, 3040327050665978],[84873789289331045983722000000000],[],[-66402079758942684578276679312896, 2993199086649138391807403399680, -5476371166447767781334604800, 643503300442300258230160, 507894343222194427630, 41851750123858417],[-40946891763874116975808164636160, 714967030954268358961931244800, -1038293628886802396380144000, 95836486480958797901600, 90626970606739324550, 7600817626664945]⟩
def Q3 : Co := [-12510203297320330324027882401477928549858118656, 29378598858074756070138151054060271189676928, -4006369010047611698340426883446573541824, -2837439364520998102074381127083221848, -230812570829978388468049752058436]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[74888637608233275867990000000000],[159762426897564321851712000000000],[84873789289331045983722000000000],[-35104685362190455926390926145536, -266016509019511803353308497920, 415317451554720958552057600, -38334594592383519160640, -36250788242695729820, -3040327050665978],[-88069037827282332420756240000000, 24962879202744425289330000000],[-52964352465091876494365313854464, 290979388222256228642638497920, -415317451554720958552057600, 38334594592383519160640, 36250788242695729820, 3040327050665978]⟩
def Q4 : Co := [-407824883844034684678090934063611574982671872, 536045439521962700195225578428553408423936, -39152168971794842589818687949743666688, -44504271577782858772750575982306576, -3786530259643176724412206116632]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [143386778140563978861911520000000, 49925758405488850578660000000]=true := by decide +kernel
def W0 : Co := [40946891763874116975808164636160, -714967030954268358961931244800, 1038293628886802396380144000, -95836486480958797901600, -90626970606739324550, -7600817626664945]
def W2 : Co := [39783952246042819941599073854464, -266016509019511803353308497920, 415317451554720958552057600, -38334594592383519160640, -36250788242695729820, -3040327050665978]
def W3 : Co := [25455187995068567602468514676736, -2278232055694870032845472154880, 4438077537560965384954460800, -547666813961341460328560, -417267372615455103080, -34250932497193472]
def W4 : Co := [9649497367121888323922411468800, 2544248564714381836198780652800, -4853394989115686343506518400, 586001408553724979489200, 453518160858150832900, 37291259547859450]
def W5 : Co := [12017460701217759518557149218304, 423987642732012130319292746880, -622976177332081437828086400, 57501891888575278740960, 54376182364043594730, 4560490575998967]
def W8 : Co := [39783952246042819941599073854464, -266016509019511803353308497920, 415317451554720958552057600, -38334594592383519160640, -36250788242695729820, -3040327050665978]
def W9 : Co := [31909436824239169489356686145536, 290979388222256228642638497920, -415317451554720958552057600, 38334594592383519160640, 36250788242695729820, 3040327050665978]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W5 W9),[],[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,w2,0⟩ (support c)+
    dot ⟨w5+w9,0,0,0,w3,w4⟩ (support d)+
    dot ⟨0,0,0,w9,0,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=143386778140563978861911520000000) (β:=49925758405488850578660000000) (by decide) affine (f2.hold z.2.2.1)
end I4

namespace I5
def B : Int := 1708187200
def P : Co := [-1467632, 4442564, -140976, 453]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[664651136, 15605832, -30804],[1104561312, -2778836, 15402],[1104561312, -2778836, 15402],[],[],[]⟩
def Q0 : Co := [38382011392, -71218848]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1507224000],[1690374904, 39281478, -143601],[1025723768, 23675646, -112797],[-664651136, -15605832, 30804],[-664651136, -15605832, 30804],[]⟩
def Q1 : Co := [130697717952, -296396088]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1507224000],[2716098672, 62957124, -256398],[1208874672, 62957124, -256398],[-664651136, -15605832, 30804],[-1690374904, -39281478, 143601],[-183150904, -39281478, 143601]⟩
def Q2 : Co := [130697717952, -296396088]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[664651136, 15605832, -30804],[1873525808, 78562956, -287202],[1708187200],[],[-1104561312, 2778836, -15402],[-439910176, 18384668, -46206]⟩
def Q3 : Co := [405402256112, -2395842708]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1507224000],[3215411200],[1708187200],[-165338608, -78562956, 287202],[-1873525808, -78562956, 287202],[-1208874672, -62957124, 256398]⟩
def Q4 : Co := [-705179703408, 3059853732]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H0) [2873773760, 10048160]=true := by decide +kernel
def W0 : Co := [439910176, -18384668, 46206]
def W2 : Co := [842572864, -15605832, 30804]
def W3 : Co := [664651136, 15605832, -30804]
def W4 : Co := [585813592, 42060314, -159003]
def W5 : Co := [183150904, 39281478, -143601]
def W8 : Co := [842572864, -15605832, 30804]
def W9 : Co := [499312528, -62957124, 256398]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),W9,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,w2,0⟩ (support c)+
    dot ⟨w4+w5,w9,0,0,w3,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=2873773760) (β:=10048160) (by decide) affine (f0.hold z.1)
end I5

end Quint05
