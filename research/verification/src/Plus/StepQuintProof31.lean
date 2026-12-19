import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I182
def B : Int := 7582000000
def P : Co := [-15746816, 24003712, -140028, 69]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1338000000],[8920000000],[7582000000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4543001024, 7679928, -2346],[6104379488, -1609964, 1173],[4766379488, -1609964, 1173],[-1338000000],[-1338000000],[]⟩
def Q1 : Co := [9674453024, -2711976]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[6690000000],[11393859648, 49162056, -28842],[4703859648, 49162056, -28842],[-4543001024, -7679928, 2346],[-4543001024, -7679928, 2346],[]⟩
def Q2 : Co := [98315823648, -33341352]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[4543001024, 7679928, -2346],[9246860672, 56841984, -31188],[7582000000],[-1338000000],[-6104379488, 1609964, -1173],[-1561378464, 9289892, -3519]⟩
def Q3 : Co := [273090398224, -202239276]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[6690000000],[14272000000],[7582000000],[-1664860672, -56841984, 31188],[-9246860672, -56841984, 31188],[-4703859648, -49162056, 28842]⟩
def Q4 : Co := [-381080674896, 238292604]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [12737760000, 4460000]=true := by decide +kernel
def W0 : Co := [4766379488, -1609964, 1173]
def W2 : Co := [1561378464, -9289892, 3519]
def W3 : Co := [2815620512, 1609964, -1173]
def W4 : Co := [3205001024, 7679928, -2346]
def W5 : Co := [3142481184, 58451948, -32361]
def W8 : Co := [2146998976, -7679928, 2346]
def W9 : Co := [2878140352, -49162056, 28842]
def L0 : Six Co := ⟨(plus W0 W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,W9,[],W3,W4,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2+w5,0,0⟩ (support c)+
    dot ⟨w5,w9,0,w3,w4,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=12737760000) (β:=4460000) (by decide) affine (f1.hold z.2.1)
end I182

namespace I183
def B : Int := 4789920
def P : Co := [464635, -660787, 949, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[973270, -14384, -6],[4696096, -15272, -24],[4696096, -15272, -24],[],[],[]⟩
def Q0 : Co := [3521108, 1428]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2599835, -7192, -3],[5081719, -7784, -15],[2481884, -592, -12],[-973270, 14384, 6],[-973270, 14384, 6],[]⟩
def Q1 : Co := [-869176, -408]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[4226400],[6708284, -592, -12],[2481884, -592, -12],[-2599835, 7192, 3],[-2599835, 7192, 3],[]⟩
def Q2 : Co := [-869176, -408]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[4226400],[7949226, -888, -18],[3722826, -888, -18],[-973270, 14384, 6],[-3455154, 14976, 18],[-2481884, 592, 12]⟩
def Q3 : Co := [-869176, -408]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4226400],[9016320],[4789920],[],[-4696096, 15272, 24],[-3722826, 888, 18]⟩
def Q4 : Co := [-913580, -204]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [8988144, 28176]=true := by decide +kernel
def W0 : Co := [2481884, -592, -12]
def W2 : Co := [2481884, -592, -12]
def W3 : Co := [1240942, -296, -6]
def W4 : Co := [1626565, 7192, 3]
def W5 : Co := [1626565, 7192, 3]
def W6 : Co := [973270, -14384, -6]
def W9 : Co := [3253130, 14384, 6]
def L0 : Six Co := ⟨(plus W0 W3),W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,W3,[],(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z9 : 0≤w9) :
    dot ⟨w0+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,w3,0,w4+w5⟩ (support d)+
    dot ⟨0,0,0,0,w6,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=8988144) (β:=28176) (by decide) affine (f3.hold z.2.2.2.1)
end I183

namespace I184
def B : Int := 32912000
def P : Co := [-1519528, 7100084, 21066, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[6593688, 112944, 18],[32159104, 160272, 24],[32159104, 160272, 24],[],[],[]⟩
def Q0 : Co := [18888360, 3060]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[21557896, 37648, 6],[34340604, 61312, 9],[12782708, 23664, 3],[-6593688, -112944, -18],[-6593688, -112944, -18],[]⟩
def Q1 : Co := [-2913392, -408]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[29040000],[54605416, 47328, 6],[25565416, 47328, 6],[-21557896, -37648, -6],[-21557896, -37648, -6],[]⟩
def Q2 : Co := [-2913392, -408]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[21557896, 37648, 6],[47123312, 84976, 12],[25565416, 47328, 6],[-6593688, -112944, -18],[-19376396, -136608, -21],[-12782708, -23664, -3]⟩
def Q3 : Co := [-2913392, -408]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[29040000],[61952000],[32912000],[],[-32159104, -160272, -24],[-25565416, -47328, -6]⟩
def Q4 : Co := [-10148184, -1836]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [66095040, 19360]=true := by decide +kernel
def W0 : Co := [12782708, 23664, 3]
def W2 : Co := [12782708, 23664, 3]
def W3 : Co := [12782708, 23664, 3]
def W4 : Co := [14964208, -75296, -12]
def W5 : Co := [12782708, 23664, 3]
def W6 : Co := [6593688, 112944, 18]
def W8 : Co := [7482104, -37648, -6]
def W9 : Co := [14964208, -75296, -12]
def L0 : Six Co := ⟨(plus W0 W3),W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],W9,W3,[],W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,(plus W8 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2+w5,0,0⟩ (support c)+
    dot ⟨w5,0,w9,w3,0,w4⟩ (support d)+
    dot ⟨0,0,0,0,w6,w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h6 : R 1 a e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=66095040) (β:=19360) (by decide) affine (f2.hold z.2.2.1)
end I184

namespace I185
def B : Int := 44650500
def P : Co := [3885196, -41019836, 408741, -1226, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[7879500],[52530000],[44650500],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[18786818, 1557444, -7866, 8],[57644332, -1294794, 7866, -8],[44650500],[-7879500],[-19042125],[-11162625]⟩
def Q1 : Co := [-29229392, 3222656, -4352]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[39397500],[57644332, -1294794, 7866, -8],[38857514, -2852238, 15732, -16],[-18786818, -1557444, 7866, -8],[-29949443, -1557444, 7866, -8],[-11162625]⟩
def Q2 : Co := [57642444, -2416992, 3264]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[39397500],[50560125],[11162625],[-7879500],[-7879500],[]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[39397500],[84048000],[44650500],[-12993832, 1294794, -7866, 8],[-57644332, 1294794, -7866, 8],[-18246832, 1294794, -7866, 8]⟩
def Q4 : Co := [-28413052, -805664, 1088]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [82997400, 262650]=true := by decide +kernel
def W0 : Co := [33487875]
def W2 : Co := [27694889, -2852238, 15732, -16]
def W3 : Co := [11162625]
def W4 : Co := [10907318, 1557444, -7866, 8]
def W5 : Co := [20610682, -1557444, 7866, -8]
def W7 : Co := [5792986, 2852238, -15732, 16]
def W8 : Co := [20610682, -1557444, 7866, -8]
def L0 : Six Co := ⟨(plus W0 W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],W0,[],W4⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],W2,[],W5⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],(plus W4 W5),W3,[],[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W8),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 5 b d) (h5 : R 5 c d) (h7 : R 1 b e) (h8 : R 1 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0,0,w4⟩ (support b)+
    dot ⟨0,w8,0,w2,0,w5⟩ (support c)+
    dot ⟨0,0,w4+w5,w3,0,0⟩ (support d)+
    dot ⟨0,0,0,0,w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 5 b d) (h5 : R 5 c d) (h7 : R 1 b e) (h8 : R 1 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=82997400) (β:=262650) (by decide) affine (f1.hold z.2.1)
end I185

namespace I186
def B : Int := 72012000
def P : Co := [8424837, -14791671, 14831, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[14529708, -87296, -12],[70508619, -120998, -21],[70508619, -120998, -21],[],[],[]⟩
def Q0 : Co := [15274840, 2040]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[39034854, -43648, -6],[95013765, -77350, -15],[55978911, -33702, -9],[-14529708, 87296, 12],[-33189345, 98530, 15],[-18659637, 11234, 3]⟩
def Q1 : Co := [-2478872, -408]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[63540000],[119518911, -33702, -9],[55978911, -33702, -9],[-39034854, 43648, 6],[-57694491, 54882, 9],[-18659637, 11234, 3]⟩
def Q2 : Co := [-2478872, -408]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[63540000],[82199637, -11234, -3],[18659637, -11234, -3],[-14529708, 87296, 12],[-14529708, 87296, 12],[]⟩
def Q3 : Co := [-2478872, -408]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[63540000],[135552000],[72012000],[],[-70508619, 120998, 21],[-55978911, 33702, 9]⟩
def Q4 : Co := [-7838224, -816]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [123648840, 42360]=true := by decide +kernel
def W0 : Co := [37319274, -22468, -6]
def W2 : Co := [37319274, -22468, -6]
def W3 : Co := [18659637, -11234, -3]
def W4 : Co := [24505146, 43648, 6]
def W5 : Co := [24505146, 43648, 6]
def W6 : Co := [14529708, -87296, -12]
def W7 : Co := [24505146, 43648, 6]
def W8 : Co := [24505146, 43648, 6]
def L0 : Six Co := ⟨(plus W0 W3),W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W7,W0,[],W4⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],W5⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],(plus W4 W5),W3,[],[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,(plus W7 W8)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 5 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w7,w0,0,w4⟩ (support b)+
    dot ⟨0,0,w8,w2,0,w5⟩ (support c)+
    dot ⟨0,0,w4+w5,w3,0,0⟩ (support d)+
    dot ⟨0,0,0,0,w6,w7+w8⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 5 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=123648840) (β:=42360) (by decide) affine (f1.hold z.2.1)
end I186

end Quint05
