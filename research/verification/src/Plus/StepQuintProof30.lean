import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I177
def B : Int := 16456000
def P : Co := [-1519528, 7100084, 21066, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[3296844, 56472, 9],[16079552, 80136, 12],[16079552, 80136, 12],[],[],[]⟩
def Q0 : Co := [4722090, 765]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[7037896, 37648, 6],[19820604, 61312, 9],[12782708, 23664, 3],[-3296844, -56472, -9],[-3296844, -56472, -9],[]⟩
def Q1 : Co := [-728348, -102]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10778948, 18824, 3],[23561656, 42488, 6],[12782708, 23664, 3],[-7037896, -37648, -6],[-7037896, -37648, -6],[]⟩
def Q2 : Co := [-728348, -102]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[14520000],[27302708, 23664, 3],[12782708, 23664, 3],[-10778948, -18824, -3],[-10778948, -18824, -3],[]⟩
def Q3 : Co := [-728348, -102]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[14520000],[30976000],[16456000],[],[-16079552, -80136, -12],[-12782708, -23664, -3]⟩
def Q4 : Co := [-2537046, -459]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [33047520, 9680]=true := by decide +kernel
def W0 : Co := [12782708, 23664, 3]
def W2 : Co := [12782708, 23664, 3]
def W5 : Co := [12782708, 23664, 3]
def W6 : Co := [3296844, 56472, 9]
def W7 : Co := [3741052, -18824, -3]
def W8 : Co := [3741052, -18824, -3]
def W9 : Co := [3741052, -18824, -3]
def L0 : Six Co := ⟨W0,W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W7,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,W5,[],[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,(plus (plus W7 W8) W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w7,w0,0,0⟩ (support b)+
    dot ⟨w5,0,w8,w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,w5,0,0⟩ (support d)+
    dot ⟨0,0,0,0,w6,w7+w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h5 h6 h7 h8 h9
      (val t W0) (val t W2) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=33047520) (β:=9680) (by decide) affine (f1.hold z.2.1)
end I177

namespace I178
def B : Int := 1169005000
def P : Co := [4119441, -77140032, 1012174, 2192, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[206295000],[1375300000],[1169005000],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[414957702, 4668522, 14114, 6],[1504996255, 18547805, 35285, 15],[1169005000],[-206295000],[-206295000],[]⟩
def Q1 : Co := [-2888695233, -3459942, -1377]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1031475000],[1422364952, 8106772, 14114, 6],[390889952, 8106772, 14114, 6],[-414957702, -4668522, -14114, -6],[-414957702, -4668522, -14114, -6],[]⟩
def Q2 : Co := [-1398724096, -3075504, -1224]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1031475000],[1504996255, 18547805, 35285, 15],[1090038553, 13879283, 21171, 9],[-414957702, -4668522, -14114, -6],[-805847654, -12775294, -28228, -12],[-390889952, -8106772, -14114, -6]⟩
def Q3 : Co := [-1398724096, -3075504, -1224]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1031475000],[2200480000],[1169005000],[-335991255, -18547805, -35285, -15],[-1504996255, -18547805, -35285, -15],[-473521255, -18547805, -35285, -15]⟩
def Q4 : Co := [5686143425, 9610950, 3825]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [2014814500, 6876500]=true := by decide +kernel
def W0 : Co := [1169005000]
def W2 : Co := [390889952, 8106772, 14114, 6]
def W4 : Co := [699148601, 5772511, 7057, 3]
def W5 : Co := [616517298, -4668522, -14114, -6]
def W7 : Co := [78966447, -13879283, -21171, -9]
def W9 : Co := [616517298, -4668522, -14114, -6]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),W7,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],W4,[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W9),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2+w4,w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,w9,0,w4,0,w5⟩ (support d)+
    dot ⟨0,0,0,0,w7+w9,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h2 h4 h5 h7 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W7) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2014814500) (β:=6876500) (by decide) affine (f2.hold z.2.2.1)
end I178

namespace I179
def B : Int := 279837012240
def P : Co := [-180801221, 506083478, -32625433, -347188, 17933, 278, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[50860753651, -2403421616, 160176934, 1231096, -6509, -56],[313908802989, -7419042138, 152625966, 10487688, 123009, 402],[279837012240],[],[],[]⟩
def Q0 : Co := [-51261973667852, -1175559690000, -80276619632, -1025509632, -3565988]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[100899680175, 24088820148, 175278870, -17282088, -265545, -972],[313908802989, -7419042138, 152625966, 10487688, 123009, 402],[263048049338, -5015620522, -7550968, 9256592, 129518, 458],[-50860753651, 2403421616, -160176934, -1231096, 6509, 56],[-50860753651, 2403421616, -160176934, -1231096, 6509, 56],[]⟩
def Q1 : Co := [358896320292704, -9404477520000, -642212957056, -8204077056, -28527904]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[246915010800],[353419572207, -15753931143, -11326452, 13884888, 194277, 687],[106504561407, -15753931143, -11326452, 13884888, 194277, 687],[-100899680175, -24088820148, -175278870, 17282088, 265545, 972],[-100899680175, -24088820148, -175278870, 17282088, 265545, 972],[]⟩
def Q2 : Co := [-325725880350150, 3294186986394, 454869731646, 6311361078, 22703976]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[246915010800],[459924133614, -31507862286, -22652904, 27769776, 388554, 1374],[213009122814, -31507862286, -22652904, 27769776, 388554, 1374],[-100899680175, -24088820148, -175278870, 17282088, 265545, 972],[-207404241582, -8334889005, -163952418, 3397200, 71268, 285],[-106504561407, 15753931143, 11326452, -13884888, -194277, -687]⟩
def Q3 : Co := [-325725880350150, 3294186986394, 454869731646, 6311361078, 22703976]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[246915010800],[526752023040],[279837012240],[-34071790749, 7419042138, -152625966, -10487688, -123009, -402],[-313908802989, 7419042138, -152625966, -10487688, -123009, -402],[-213009122814, 31507862286, 22652904, -27769776, -388554, -1374]⟩
def Q4 : Co := [343817414075448, 3991663237212, -187249886604, -3393135468, -13314060]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [576135025200, 16461000720]=true := by decide +kernel
def W0 : Co := [263048049338, -5015620522, -7550968, 9256592, 129518, 458]
def W2 : Co := [106504561407, -15753931143, -11326452, 13884888, 194277, 687]
def W4 : Co := [106504561407, -15753931143, -11326452, 13884888, 194277, 687]
def W5 : Co := [146015330625, -24088820148, -175278870, 17282088, 265545, 972]
def W6 : Co := [16788962902, 5015620522, 7550968, -9256592, -129518, -458]
def W7 : Co := [50038926524, 26492241764, 15101936, -18513184, -259036, -916]
def W9 : Co := [146015330625, -24088820148, -175278870, 17282088, 265545, 972]
def L0 : Six Co := ⟨W0,W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),W7,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,W4,[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W6 W7),W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w0,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2+w4,w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,w4,0,w5⟩ (support d)+
    dot ⟨0,0,0,0,w6+w7,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h4 h5 h6 h7 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=576135025200) (β:=16461000720) (by decide) affine (f1.hold z.2.1)
end I179

namespace I180
def B : Int := 32912000
def P : Co := [-1519528, 7100084, 21066, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[6593688, 112944, 18],[32159104, 160272, 24],[32159104, 160272, 24],[],[],[]⟩
def Q0 : Co := [18888360, 3060]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[14075792, 75296, 12],[39641208, 122624, 18],[25565416, 47328, 6],[-6593688, -112944, -18],[-6593688, -112944, -18],[]⟩
def Q1 : Co := [-2913392, -408]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[29040000],[41822708, 23664, 3],[12782708, 23664, 3],[-14075792, -75296, -12],[-14075792, -75296, -12],[]⟩
def Q2 : Co := [-2913392, -408]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[29040000],[54605416, 47328, 6],[25565416, 47328, 6],[-14075792, -75296, -12],[-26858500, -98960, -15],[-12782708, -23664, -3]⟩
def Q3 : Co := [-2913392, -408]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[29040000],[61952000],[32912000],[],[-32159104, -160272, -24],[-25565416, -47328, -6]⟩
def Q4 : Co := [-10148184, -1836]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [66095040, 19360]=true := by decide +kernel
def W0 : Co := [25565416, 47328, 6]
def W2 : Co := [12782708, 23664, 3]
def W4 : Co := [12782708, 23664, 3]
def W5 : Co := [14964208, -75296, -12]
def W6 : Co := [6593688, 112944, 18]
def W7 : Co := [7482104, -37648, -6]
def W9 : Co := [14964208, -75296, -12]
def L0 : Six Co := ⟨W0,W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W4),[],W7,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,W4,[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,(plus W7 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w0,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2+w4,0,w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,w4,0,w5⟩ (support d)+
    dot ⟨0,0,0,0,w6,w7+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 0 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h4 h5 h6 h7 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=66095040) (β:=19360) (by decide) affine (f1.hold z.2.1)
end I180

namespace I181
def B : Int := 2241620
def P : Co := [827, -1432, 31, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 2 := by decide +kernel
def H0 : Six Co := ⟨[395580],[2637200],[2241620],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1114540, -75240, -760],[2097220, -84550, -1520],[1701640, -84550, -1520],[-395580],[-395580],[]⟩
def Q1 : Co := [3215788000, 29457600]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1977900],[2960580, -9310, -760],[982680, -9310, -760],[-1114540, 75240, 760],[-1114540, 75240, 760],[]⟩
def Q2 : Co := [-1575981600, -19638400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1903354, 9383, 596],[2886034, 73, -164],[2241620],[-395580],[-2097220, 84550, 1520],[-982680, 9310, 760]⟩
def Q3 : Co := [-1622286880, -4237760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1977900],[4219520],[2241620],[-644414, -73, 164],[-2886034, -73, 164],[-982680, 9310, 760]⟩
def Q4 : Co := [-17519520, -5581440]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [3692080, 131860]=true := by decide +kernel
def W0 : Co := [1701640, -84550, -1520]
def W2 : Co := [982680, -9310, -760]
def W3 : Co := [539980, 84550, 1520]
def W4 : Co := [718960, -75240, -760]
def W5 : Co := [788814, 84623, 1356]
def W8 : Co := [74546, -9383, -596]
def W9 : Co := [1258940, 9310, 760]
def L0 : Six Co := ⟨(plus W0 W3),[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],W3,W4,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w3,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w2,0,0⟩ (support c)+
    dot ⟨0,w9,0,w3,w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=3692080) (β:=131860) (by decide) affine (f2.hold z.2.2.1)
end I181

end Quint05
