import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I113
def B : Int := 11484480456000000
def P : Co := [225517866363, -479444352255, -946837230, 4254710, 12915, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[5560030374656175, -149439608325000, -8351400950, 1216276200, 1311975],[12557858942295153, 296733360158856, 184866106742, -2449700136, -2999367],[6997828567638978, 446172968483856, 193217507692, -3665976336, -4311342],[],[],[]⟩
def Q0 : Co := [-58518468732073659000, 2852548275296017000, -4303459616085000, -12569717601000]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[16243765574774427, -168785763837696, -74544415622, 1678810176, 1944747],[18539293907529909, 123850089060768, -13712937274, -1062098208, -1101051],[6997828567638978, 446172968483856, 193217507692, -3665976336, -4311342],[-5560030374656175, 149439608325000, 8351400950, -1216276200, -1311975],[-7855558707411657, -143196244573464, -52480077398, 1524632184, 1733823],[-2295528332755482, -292635852898464, -60831478348, 2740908384, 3045798]⟩
def Q1 : Co := [-34203109317872336640, 663048168393335040, -95844608052480, -3559114702080]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[20673432579244518, -292635852898464, -60831478348, 2740908384, 3045798],[22968960912000000],[11484480456000000],[-7054813451529909, -123850089060768, 13712937274, 1062098208, 1101051],[-18539293907529909, -123850089060768, 13712937274, 1062098208, 1101051],[-2295528332755482, -292635852898464, -60831478348, 2740908384, 3045798]⟩
def Q2 : Co := [100746840242739878520, -1703345545263439720, 3200957211077640, 7452397630440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[11541465339890931, -322322879423088, -206930444966, 2603878128, 3210291],[18539293907529909, 123850089060768, -13712937274, -1062098208, -1101051],[11484480456000000],[],[-6997828567638978, -446172968483856, -193217507692, 3665976336, 4311342],[-6997828567638978, -446172968483856, -193217507692, 3665976336, 4311342]⟩
def Q3 : Co := [190630330926813309600, -2127178587950445600, 1477966139647200, 10104061111200]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[22968960912000000],[22968960912000000],[2295528332755482, 292635852898464, 60831478348, -2740908384, -3045798],[-5560030374656175, 149439608325000, 8351400950, -1216276200, -1311975],[-5560030374656175, 149439608325000, 8351400950, -1216276200, -1311975],[]⟩
def Q4 : Co := [-198655593119607192480, 314927689524533280, -279619126587360, -1427626438560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [26069770635120000, 114844804560000]=true := by decide +kernel
def W0 : Co := [4702300234883496, 153537115585392, 132386029344, -925067952, -1265544]
def W2 : Co := [4702300234883496, 153537115585392, 132386029344, -925067952, -1265544]
def W3 : Co := [5560030374656175, -149439608325000, -8351400950, 1216276200, 1311975]
def W4 : Co := [5981434965234756, -172883271098088, -198579044016, 1387601928, 1898316]
def W5 : Co := [4486651888361022, -446172968483856, -193217507692, 3665976336, 4311342]
def W6 : Co := [2295528332755482, 292635852898464, 60831478348, -2740908384, -3045798]
def W7 : Co := [10683735200118252, -19346155512696, -66193014672, 462533976, 632772]
def W8 : Co := [4429667004470091, -123850089060768, 13712937274, 1062098208, 1101051]
def L0 : Six Co := ⟨(plus W0 W6),[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],(plus W2 W5),W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w6,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w2+w5,w8⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3+w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=26069770635120000) (β:=114844804560000) (by decide) affine (f1.hold z.2.1)
end I113

namespace I114
def B : Int := 14965800000
def P : Co := [33120007, -38097141, -1359339, 473]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[4489740000],[19455540000],[14965800000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[16009560335, 15734030, -2365],[21842585100, 7482900],[5833024765, -8251130, 2365],[-4489740000],[-4489740000],[]⟩
def Q1 : Co := [1718846500, -236500]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[16009560335, 15734030, -2365],[22705427794, -544546448, 188254],[14965800000],[-4489740000],[-10322764765, 8251130, -2365],[-5833024765, 8251130, -2365]⟩
def Q2 : Co := [2306452929670, -767958070]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[23235732541, 560280478, -190619],[29931600000],[14965800000],[-7739627794, 544546448, -188254],[-22705427794, 544546448, -188254],[-6695867459, 560280478, -190619]⟩
def Q3 : Co := [-4488280584440, 1517327240]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[29931600000],[29931600000],[6695867459, -560280478, 190619],[-16009560335, -15734030, 2365],[-16009560335, -15734030, 2365],[]⟩
def Q4 : Co := [2180108808270, -749132670]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [34705690200, 14965800]=true := by decide +kernel
def W0 : Co := [5833024765, -8251130, 2365]
def W1 : Co := [9132775235, 8251130, -2365]
def W2 : Co := [11519820335, 15734030, -2365]
def W5 : Co := [8269932541, 560280478, -190619]
def W7 : Co := [5833024765, -8251130, 2365]
def W8 : Co := [862842694, -552029348, 188254]
def W9 : Co := [7226172206, 544546448, -188254]
def L0 : Six Co := ⟨(plus W0 W1),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,W5,[],W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,(plus W7 W8),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,0,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,w0,0,0⟩ (support b)+
    dot ⟨w8,w5,0,w1,0,w2⟩ (support c)+
    dot ⟨0,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w9,w7+w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h5 : R 1 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=34705690200) (β:=14965800) (by decide) affine (f1.hold z.2.1)
end I114

namespace I117
def B : Int := 40000000
def P : Co := [6375144, -10816212, 46942, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[13914596, 44628, 1],[41340980, 235140, 5],[40000000],[],[],[]⟩
def Q0 : Co := [-7730240, -160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[48829404, -48628, -1],[62542596, 46628, 1],[13713192, 95256, 2],[-13914596, -44628, -1],[-13914596, -44628, -1],[]⟩
def Q1 : Co := [-3785120, -80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[48829404, -48628, -1],[76255788, 141884, 3],[27426384, 190512, 4],[-13914596, -44628, -1],[-27627788, -139884, -3],[-13713192, -95256, -2]⟩
def Q2 : Co := [-3785120, -80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[52573616, -190512, -4],[80000000],[40000000],[-1340980, -235140, -5],[-41340980, -235140, -5],[-27426384, -190512, -4]⟩
def Q3 : Co := [19085600, 400]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[80000000],[80000000],[27426384, 190512, 4],[-48829404, 48628, 1],[-48829404, 48628, 1],[]⟩
def Q4 : Co := [-3785120, -80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [97256000, 4000]=true := by decide +kernel
def W0 : Co := [13713192, 95256, 2]
def W1 : Co := [13713192, 95256, 2]
def W2 : Co := [34914808, -93256, -2]
def W3 : Co := [12573616, -190512, -4]
def W5 : Co := [34914808, -93256, -2]
def W7 : Co := [13713192, 95256, 2]
def W8 : Co := [13713192, 95256, 2]
def W9 : Co := [3744212, -141884, -3]
def L0 : Six Co := ⟨(plus W0 W1),W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,W1,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,(plus W7 W8),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,w1,0,w2⟩ (support c)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=97256000) (β:=4000) (by decide) affine (f2.hold z.2.2.1)
end I117

namespace I118
def B : Int := 30231792000000000000
def P : Co := [13990369322336256, -23132762258374656, 41017498685440, 217661319680, 106031040, 17864, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[10571777557919465472, -58451315235471360, 333282817822720, 223702025280, 45489360, 2903],[31298192480127320064, 85888949091655680, 336342974960640, 153000423360, 24448320, 1311],[30231792000000000000],[],[],[]⟩
def Q0 : Co := [342105688403510722560, 876479315171880960, -111190795594240, -217190064640, -25344640]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[32388181565762322432, -48476582850908160, 221933532120320, 155026483680, 32079660, 2068],[44906178418551963648, 28527118081781760, 765039284480, -17675400480, -5260260, -398],[12517996852789641216, 77003700932689920, -221168492835840, -172701884160, -37339920, -2466],[-10571777557919465472, 58451315235471360, -333282817822720, -223702025280, -45489360, -2903],[-10571777557919465472, 58451315235471360, -333282817822720, -223702025280, -45489360, -2903],[]⟩
def Q1 : Co := [-1559211947712707788800, 1949274347039539200, 2106893674195200, 549264247200, 41182200]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[47945587147210358784, -77003700932689920, 221168492835840, 172701884160, 37339920, 2466],[60463584000000000000],[20726414922207854592, 144340264327127040, 3060157137920, -70701601920, -21041040, -1592],[-10571777557919465472, 58451315235471360, -333282817822720, -223702025280, -45489360, -2903],[-23089774410709106688, -18552385697218560, -112114324986880, -51000141120, -8149440, -437],[-12517996852789641216, -77003700932689920, 221168492835840, 172701884160, 37339920, 2466]⟩
def Q2 : Co := [-1569056369471973457920, -4601595799792926720, -1955443429560320, -296891227520, -15277520]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[39737169077792145408, -144340264327127040, -3060157137920, 70701601920, 21041040, 1592],[60463584000000000000],[30231792000000000000],[-1066400480127320064, -85888949091655680, -336342974960640, -153000423360, -24448320, -1311],[-31298192480127320064, -85888949091655680, -336342974960640, -153000423360, -24448320, -1311],[-20726414922207854592, -144340264327127040, -3060157137920, 70701601920, 21041040, 1592]⟩
def Q3 : Co := [4345374576493878312960, -173432209458032640, -2147153123235840, -584447202240, -41742240]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[60463584000000000000],[60463584000000000000],[12517996852789641216, 77003700932689920, -221168492835840, -172701884160, -37339920, -2466],[-32388181565762322432, 48476582850908160, -221933532120320, -155026483680, -32079660, -2068],[-32388181565762322432, 48476582850908160, -221933532120320, -155026483680, -32079660, -2068],[]⟩
def Q4 : Co := [-1559211947712707788800, 1949274347039539200, 2106893674195200, 549264247200, 41182200]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [82956037248000000000, 30231792000000000]=true := by decide +kernel
def W0 : Co := [12517996852789641216, 77003700932689920, -221168492835840, -172701884160, -37339920, -2466]
def W1 : Co := [8208418069418213376, 67336563394437120, 224228649973760, 102000282240, 16298880, 874]
def W2 : Co := [21816404007842856960, 9974732384563200, -111349285702400, -68675541600, -13409700, -835]
def W3 : Co := [9505377077792145408, -144340264327127040, -3060157137920, 70701601920, 21041040, 1592]
def W5 : Co := [29165391519872679936, -85888949091655680, -336342974960640, -153000423360, -24448320, -1311]
def W7 : Co := [12517996852789641216, 77003700932689920, -221168492835840, -172701884160, -37339920, -2466]
def W8 : Co := [15557405581448036352, -28527118081781760, -765039284480, 17675400480, 5260260, 398]
def L0 : Six Co := ⟨(plus W0 W1),W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W1,[],(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w1,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1,0,w2+w8⟩ (support c)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=82956037248000000000) (β:=30231792000000000) (by decide) affine (f2.hold z.2.2.1)
end I118

end Pan04
