import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I73
def B : Int := 10
def P : Co := [-11, 14, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[4, -1],[11],[10],[],[],[]⟩
def Q0 : Co := [-10]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[11],[11],[7, 1],[-4, 1],[-4, 1],[]⟩
def Q1 : Co := [10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[13, -1],[20],[10],[-8, -1],[-11],[]⟩
def Q2 : Co := [-20]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[8, 1],[18, 1],[10],[-1],[-11],[-3, 1]⟩
def Q3 : Co := [10]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[20],[20],[7, 1],[-13, 1],[-13, 1],[]⟩
def Q4 : Co := [10]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H1) (per H2)) [45, 1]=true := by decide +kernel
def W0 : Co := [7, 1]
def W2 : Co := [3, -1]
def W3 : Co := [3, -1]
def W4 : Co := [4, 2]
def W5 : Co := [7, 1]
def W8 : Co := [7, 1]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],[],W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],(plus W3 W4),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 0 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0,0,0⟩ (support b)+
    dot ⟨w8,0,0,w5,w2,0⟩ (support c)+
    dot ⟨w5,0,0,0,w3+w4,0⟩ (support d)+
    dot ⟨0,0,0,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 0 c e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h8
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W8)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=45) (β:=1) (by decide) affine ((f1.hold z.2.1).add (f2.hold z.2.2.1))
end I73

namespace I74
def B : Int := 210690000
def P : Co := [-48584375, 199392500, 1228350, 2180, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[69498375, -3857400, -11025, -6],[231759000],[210690000],[],[],[]⟩
def Q0 : Co := [-62912250, -538200, -360]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[231759000],[231759000],[162260625, 3857400, 11025, 6],[-69498375, 3857400, 11025, 6],[-69498375, 3857400, 11025, 6],[]⟩
def Q1 : Co := [62912250, 538200, 360]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[349735625, -583500, -3675, -2],[421380000],[210690000],[-183329625, -3857400, -11025, -6],[-254974000, -4440900, -14700, -8],[-71644375, -583500, -3675, -2]⟩
def Q2 : Co := [-63436250, 418600, 280]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[183329625, 3857400, 11025, 6],[394019625, 3857400, 11025, 6],[210690000],[-21069000],[-231759000],[-48429375, 3857400, 11025, 6]⟩
def Q3 : Co := [62912250, 538200, 360]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[421380000],[421380000],[71644375, 583500, 3675, 2],[-183329625, -3857400, -11025, -6],[-231759000],[]⟩
def Q4 : Co := [524000, -956800, -640]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H1) (per H2)) [958639500, 2106900]=true := by decide +kernel
def W0 : Co := [162260625, 3857400, 11025, 6]
def W3 : Co := [48429375, -3857400, -11025, -6]
def W4 : Co := [113831250, 7714800, 22050, 12]
def W5 : Co := [139045625, -583500, -3675, -2]
def W7 : Co := [48429375, -3857400, -11025, -6]
def W8 : Co := [166406000, -4440900, -14700, -8]
def W9 : Co := [23215000, 4440900, 14700, 8]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W5 W9),[],[],[],(plus W3 W4),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W9,W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 0 d e)
    (w0 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w8⟩ (support c)+
    dot ⟨w5+w9,0,0,0,w3+w4,0⟩ (support d)+
    dot ⟨0,0,w8,w9,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h3 h4 h5 h7 h8 h9
      (val t W0) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=958639500) (β:=2106900) (by decide) affine ((f1.hold z.2.1).add (f2.hold z.2.2.1))
end I74

namespace I75
def B : Int := 60
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[20, -2],[66],[60],[],[],[]⟩
def Q0 : Co := [-40]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[66],[66],[46, 2],[-20, 2],[-20, 2],[]⟩
def Q1 : Co := [40]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[100],[120],[60],[-53],[-73],[-20]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[53],[113],[60],[-6],[-66],[-20]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[120],[120],[20],[-46],[-66],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [138, 6]=true := by decide +kernel
def W0 : Co := [46, 2]
def W3 : Co := [14, -2]
def W4 : Co := [26, 2]
def W5 : Co := [40]
def W7 : Co := [20]
def W8 : Co := [47]
def W9 : Co := [7]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],[],[],(plus W3 W4),W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W8 W9),[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w0 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w8⟩ (support c)+
    dot ⟨w5,0,0,0,w3+w4,w9⟩ (support d)+
    dot ⟨0,0,w8+w9,0,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h0 h3 h4 h5 h7 h8 h9
      (val t W0) (val t W3) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=138) (β:=6) (by decide) affine (f1.hold z.2.1)
end I75

namespace I76
def B : Int := 2040
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1224],[1632],[1632],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2788, 68],[2788, 68],[1564, 68],[-1224],[-1224],[]⟩
def Q1 : Co := [46240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[3105, -15],[4080],[2040],[-1224],[-2788, -68],[-975, -15]⟩
def Q2 : Co := [-25840]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1224],[3264],[2040],[],[-1632],[-408]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4080],[4080],[975, 15],[-1813, -53],[-2788, -68],[]⟩
def Q4 : Co := [-20400]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [4692, 204]=true := by decide +kernel
def W0 : Co := [408]
def W2 : Co := [589, 53]
def W3 : Co := [1224]
def W4 : Co := [1156, 68]
def W5 : Co := [476, -68]
def W7 : Co := [975, 15]
def W8 : Co := [1292, -68]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,w2,w8⟩ (support c)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
end I76

end Pan04
