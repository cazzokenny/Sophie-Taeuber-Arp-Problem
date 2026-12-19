import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I81
def B : Int := 562864134600000
def P : Co := [1442981210269, -1974792221988, 6149335266, 30887028, 23409]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[438649373872188, -3620664130932, -9318561084, -4775436],[438649373872188, -3620664130932, -9318561084, -4775436],[438649373872188, -3620664130932, -9318561084, -4775436],[],[],[]⟩
def Q0 : Co := [16103139601001760, 25165783650240, 9741889440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[962688901767436, 905970452796, -2497130748, -1279692],[1125728269200000],[414099964342638, -958411093482, -2466677934, -1264086],[-460625690143473, 1934570540547, 4979035089, 2551581],[-623665057576037, 2840540993343, 2481904341, 1271889],[-163039367432564, 905970452796, -2497130748, -1279692]⟩
def Q1 : Co := [-7099638797472080, -14281466653920, -5528477520]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[711628304857362, 958411093482, 2466677934, 1264086],[1125728269200000],[562864134600000],[],[-438649373872188, 3620664130932, 9318561084, 4775436],[-414099964342638, 958411093482, 2466677934, 1264086]⟩
def Q2 : Co := [-7577948047530240, -11842721717760, -4584418560]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[460625690143473, -1934570540547, -4979035089, -2551581],[874725654486111, -2892981634029, -7445713023, -3815667],[414099964342638, -958411093482, -2466677934, -1264086],[-24549409529550, 2662253037450, 6851883150, 3511350],[-438649373872188, 3620664130932, 9318561084, 4775436],[]⟩
def Q3 : Co := [-2841730517823840, -4441020644160, -1719156960]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1125728269200000],[1125728269200000],[163039367432564, -905970452796, 2497130748, 1279692],[-460625690143473, 1934570540547, 4979035089, 2551581],[-460625690143473, 1934570540547, 4979035089, 2551581],[]⟩
def Q4 : Co := [1416177761824400, 5399425365600, 2090163600]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1255187020158000, 5628641346000]=true := by decide +kernel
def W1 : Co := [24549409529550, -2662253037450, -6851883150, -3511350]
def W2 : Co := [251002614713889, 2892981634029, 7445713023, 3815667]
def W3 : Co := [414099964342638, -958411093482, -2466677934, -1264086]
def W4 : Co := [251060596910074, -52440640686, -4963808682, -2543778]
def W5 : Co := [436076280613923, 727682496903, 1872848061, 959769]
def W7 : Co := [502063211623963, 2840540993343, 2481904341, 1271889]
def W9 : Co := [163039367432564, -905970452796, 2497130748, 1279692]
def L0 : Six Co := ⟨[],(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W1,(plus W2 W5)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),[],W5,[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W9,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 5 b e) (h9 : R 0 d e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w1,w2+w5⟩ (support c)+
    dot ⟨w4+w9,0,w5,0,w3,0⟩ (support d)+
    dot ⟨0,0,w7,w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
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
    exact pay h1 h2 h3 h4 h5 h7 h9
      (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W7) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=1255187020158000) (β:=5628641346000) (by decide) affine (f1.hold z.2.1)
end I81

namespace I82
def B : Int := 300
def P : Co := [-144, 468, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[270],[370],[100],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[504, 1],[600],[300],[-270],[-366, 1],[-96, 1]⟩
def Q1 : Co := [10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[270],[470],[200],[],[-100],[-100]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[270],[570],[300],[],[-200],[-200]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[600],[600],[96, -1],[-270],[-270],[]⟩
def Q4 : Co := [-10]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [672, 3]=true := by decide +kernel
def W0 : Co := [4, 1]
def W1 : Co := [270]
def W2 : Co := [100]
def W4 : Co := [100]
def W5 : Co := [270]
def W6 : Co := [96, -1]
def W7 : Co := [234, 1]
def L0 : Six Co := ⟨(plus W0 W6),[],W1,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],(plus (plus W0 W2) W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],W5,[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) :
    dot ⟨w0+w6,0,w1,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w0+w2+w4,0,w7⟩ (support b)+
    dot ⟨w2,0,w5,0,0,w1⟩ (support c)+
    dot ⟨w4,0,0,0,0,w5⟩ (support d)+
    dot ⟨0,0,w7,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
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
    exact pay h0 h1 h2 h4 h5 h6 h7
      (val t W0) (val t W1) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=672) (β:=3) (by decide) affine (f1.hold z.2.1)
end I82

namespace I83
def B : Int := 280
def P : Co := [-88, 232, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[304, -3],[304, -3],[96, -12],[],[],[]⟩
def Q0 : Co := [-240]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[340, 10],[436, -2],[280],[-32, 4],[-312, 4],[-96, 12]⟩
def Q1 : Co := [160]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[464, 12],[560],[280],[-156, 2],[-436, 2],[-96, 12]⟩
def Q2 : Co := [160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[216, 8],[312, -4],[280],[],[-96, 12],[-96, 12]⟩
def Q3 : Co := [160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[560],[560],[96, -12],[-208, -9],[-304, 3],[]⟩
def Q4 : Co := [-240]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [616, 28]=true := by decide +kernel
def W2 : Co := [184, 12]
def W3 : Co := [208, 9]
def W4 : Co := [184, 12]
def W6 : Co := [96, -12]
def W7 : Co := [124, 2]
def W8 : Co := [124, 2]
def W9 : Co := [8, -1]
def L0 : Six Co := ⟨[],W6,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],[],W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W4,[],[],[],(plus W3 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,0,w4,w7⟩ (support b)+
    dot ⟨0,0,0,0,w2,w8⟩ (support c)+
    dot ⟨0,w4,0,0,0,w3+w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h2 h3 h4 h6 h7 h8 h9
      (val t W2) (val t W3) (val t W4) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=616) (β:=28) (by decide) affine (f3.hold z.2.2.2.1)
end I83

namespace I84
def B : Int := 280
def P : Co := [-88, 232, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[304, -3],[304, -3],[96, -12],[],[],[]⟩
def Q0 : Co := [-240]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[464, 12],[560],[280],[-248, -4],[-344, 8],[-96, 12]⟩
def Q1 : Co := [160]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[124, 2],[404, 2],[280],[],[-96, 12],[-96, 12]⟩
def Q2 : Co := [160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[248, 4],[528, 4],[280],[-124, -2],[-220, 10],[-96, 12]⟩
def Q3 : Co := [160]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[560],[560],[96, -12],[-208, -9],[-304, 3],[]⟩
def Q4 : Co := [-240]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [616, 28]=true := by decide +kernel
def W1 : Co := [124, 2]
def W3 : Co := [84, 7]
def W4 : Co := [184, 12]
def W5 : Co := [184, 12]
def W6 : Co := [96, -12]
def W7 : Co := [216, 8]
def W9 : Co := [40, -5]
def L0 : Six Co := ⟨[],W6,(plus W1 W3),[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,[],[],[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],W5,[],(plus W3 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W9),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 5 d e)
    (w1 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w6,w1+w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w4,0,w7⟩ (support b)+
    dot ⟨w5,0,0,0,0,w1⟩ (support c)+
    dot ⟨w4,0,0,w5,0,w3+w9⟩ (support d)+
    dot ⟨0,0,w7+w9,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 2 a c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h3 h4 h5 h6 h7 h9
      (val t W1) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=616) (β:=28) (by decide) affine (f2.hold z.2.2.1)
end I84

end Pan04
