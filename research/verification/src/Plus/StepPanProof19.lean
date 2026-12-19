import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I77
def B : Int := 100
def P : Co := [141, -158, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[30],[130],[100],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[140],[140],[31, 1],[-30],[-30],[]⟩
def Q1 : Co := [-10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[109, -1],[140],[100],[-30],[-61, -1],[-31, -1]⟩
def Q2 : Co := [10]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[120],[200],[100],[-40],[-140],[-20]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[200],[200],[80],[-120],[-140],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [251, 1]=true := by decide +kernel
def W0 : Co := [31, 1]
def W1 : Co := [69, -1]
def W2 : Co := [79, -1]
def W4 : Co := [11, 1]
def W5 : Co := [69, -1]
def W7 : Co := [20]
def W9 : Co := [60]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W4 W7),W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],(plus W4 W5),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨0,w4+w7,w2,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1,0,w2⟩ (support c)+
    dot ⟨w9,0,0,0,w4+w5,0⟩ (support d)+
    dot ⟨0,0,0,w9,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h1 h2 h4 h5 h7 h9
      (val t W0) (val t W1) (val t W2) (val t W4) (val t W5) (val t W7) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=251) (β:=1) (by decide) affine (f1.hold z.2.1)
end I77

namespace I78
def B : Int := 120
def P : Co := [-8, 52, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[72],[96],[96],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[172, -1],[172, -1],[64, -4],[-72],[-72],[]⟩
def Q1 : Co := [-80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[176, 4],[240],[120],[-72],[-136, 4],[-64, 4]⟩
def Q2 : Co := [160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[72],[192],[120],[],[-96],[-24]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[240],[240],[64, -4],[-108, -3],[-172, 1],[]⟩
def Q4 : Co := [-80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [264, 12]=true := by decide +kernel
def W0 : Co := [24]
def W2 : Co := [36, 3]
def W3 : Co := [72]
def W4 : Co := [40, -4]
def W5 : Co := [56, 4]
def W7 : Co := [64, -4]
def W8 : Co := [68, 1]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,W2,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w7,w2,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w2+w8⟩ (support c)+
    dot ⟨w4+w5,0,0,0,w3,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=264) (β:=12) (by decide) affine (f2.hold z.2.2.1)
end I78

namespace I79
def B : Int := 68880
def P : Co := [17280, -64896, 1456, 104, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[41328],[55104],[55104],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[121200, 1720, -78, -1],[137760],[35904, 1728, 234, 3],[-41328],[-57888, 1720, -78, -1],[-16560, 1720, -78, -1]⟩
def Q1 : Co := [-75680, -4160, -80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[101856, -1728, -234, -3],[137760],[68880],[-41328],[-77232, -1728, -234, -3],[-35904, -1728, -234, -3]⟩
def Q2 : Co := [33480, 4680, 90]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[41328],[110208],[68880],[],[-55104],[-13776]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[137760],[137760],[16560, -1720, 78, 1],[-41328],[-41328],[]⟩
def Q4 : Co := [42200, -520, -10]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [179088, 6888]=true := by decide +kernel
def W2 : Co := [60528, -1728, -234, -3]
def W3 : Co := [41328]
def W4 : Co := [19344, 3448, 156, 2]
def W5 : Co := [32976, -1728, -234, -3]
def W6 : Co := [13776]
def W7 : Co := [79872, 1720, -78, -1]
def W9 : Co := [2784, -1720, 78, 1]
def L0 : Six Co := ⟨W6,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus (plus W4 W5) W9),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,(plus W6 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h9 : R 0 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w6,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,w5,0,w2⟩ (support c)+
    dot ⟨w4+w5+w9,0,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,w7,w6+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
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
    exact pay h2 h3 h4 h5 h6 h7 h9
      (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=179088) (β:=6888) (by decide) affine (f1.hold z.2.1)
end I79

namespace I80
def B : Int := 28000
def P : Co := [27425, -32790, 153]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[21860, -204],[21860, -204],[21860, -204],[],[],[]⟩
def Q0 : Co := [2720]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[34315, -41],[54925, -95],[20610, -54],[-22935, 109],[-22935, 109],[]⟩
def Q1 : Co := [-480]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[35390, 54],[56000],[28000],[],[-21860, 204],[-20610, 54]⟩
def Q2 : Co := [-1280]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[22935, -109],[43545, -163],[20610, -54],[-1250, 150],[-21860, 204],[]⟩
def Q3 : Co := [-480]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[56000],[56000],[20610, -54],[-34315, 41],[-34315, 41],[]⟩
def Q4 : Co := [-480]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [63980, 28]=true := by decide +kernel
def W1 : Co := [1250, -150]
def W2 : Co := [11380, 68]
def W3 : Co := [20610, -54]
def W4 : Co := [20610, -54]
def W5 : Co := [21685, 41]
def W7 : Co := [20610, -54]
def W8 : Co := [1075, 95]
def L0 : Six Co := ⟨[],(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,W4,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W1,(plus (plus W2 W5) W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W5,[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,w4,0,0⟩ (support b)+
    dot ⟨0,0,0,0,w1,w2+w5+w8⟩ (support c)+
    dot ⟨w4,0,w5,0,w3,0⟩ (support d)+
    dot ⟨0,0,w8,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=63980) (β:=28) (by decide) affine (f1.hold z.2.1)
end I80

end Pan04
