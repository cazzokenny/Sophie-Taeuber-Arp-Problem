import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I95
def B : Int := 6222408
def P : Co := [3312, -4120, 55, 2]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[2442576, -4530, 1812],[4031592, -14131, 158],[4031592, -14131, 158],[],[],[]⟩
def Q0 : Co := [325721496, -23041392]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3966468, -2265, 906],[8298960, 178482, 1812],[4332492, 180747, 906],[-2442576, 4530, -1812],[-2442576, 4530, -1812],[]⟩
def Q1 : Co := [-2365238934, -13954212]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[5490360],[9822852, 180747, 906],[4332492, 180747, 906],[-3966468, 2265, -906],[-3966468, 2265, -906],[]⟩
def Q2 : Co := [-2365238934, -13954212]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2442576, -4530, 1812],[6775068, 176217, 2718],[6222408],[],[-4031592, 14131, -158],[-1589016, 9601, 1654]⟩
def Q3 : Co := [-2917716375, 16064286]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[5490360],[11712768],[6222408],[-552660, -176217, -2718],[-6775068, -176217, -2718],[-4332492, -180747, -906]⟩
def Q4 : Co := [7322472747, 34885530]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [11712768, 366024]=true := by decide +kernel
def W0 : Co := [1589016, -9601, -1654]
def W2 : Co := [4332492, 180747, 906]
def W3 : Co := [2442576, -4530, 1812]
def W4 : Co := [2743476, 190348, 2560]
def W7 : Co := [1523892, 2265, -906]
def W8 : Co := [1523892, 2265, -906]
def W9 : Co := [1889916, -180747, -906]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W7,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,(plus W7 W8)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w7,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w4,w9,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,0,0,w9,w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=11712768) (β:=366024) (by decide) affine (f1.hold z.2.1)
end I95

namespace I99
def B : Int := 5372
def P : Co := [1956, -3288, 121, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[1896],[4582],[2686],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3342, -247, -3],[6684, -336, -6],[4788, -336, -6],[-1896],[-1896],[]⟩
def Q1 : Co := [13651, 153]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[4740],[8082, -89, -3],[3342, -89, -3],[-3342, 247, 3],[-3342, 247, 3],[]⟩
def Q2 : Co := [-7310, -102]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1896],[7268],[5372],[],[-2686],[-2686]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4740],[10112],[5372],[-1896],[-6684, 336, 6],[-3342, 89, 3]⟩
def Q4 : Co := [-6341, -51]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [9480, 316]=true := by decide +kernel
def W0 : Co := [2686]
def W2 : Co := [3342, -89, -3]
def W3 : Co := [1896]
def W4 : Co := [2102, -336, -6]
def W7 : Co := [1446, -247, -3]
def W8 : Co := [1398, 247, 3]
def W9 : Co := [584, 336, 6]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),[],[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W7,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w4+w9,0,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,w9,w7,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=9480) (β:=316) (by decide) affine (f2.hold z.2.2.1)
end I99

namespace I100
def B : Int := 182747265707237760
def P : Co := [-63886509, 193434426, -25044521, -168796, 17253, 266, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[66088502388145800, 397698533656320, 97151823122320, -703475454720, -24584221560, -112307200],[155426130310981149, -635875236764574, 55748805727704, -182299308362, -10954778189, -54357668],[89337627922835349, -1033573770420894, -41403017394616, 521176146358, 13629443371, 57949532],[],[],[]⟩
def Q0 : Co := [-5683242049981732188550800, 236574222690743613280320, 120521644427499736880, -41621472014420220480, -221277089127833600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[102140132984456040, 21596943893021280, 111865152894480, -17064893733120, -266230710360, -1017082080],[225435033217603800, -4827004566401520, 89795158236240, 7477233684480, 96239022840, 340080240],[159346530829458000, -5224703100057840, -7356664886080, 8180709139200, 120823244400, 452387440],[-66088502388145800, -397698533656320, -97151823122320, 703475454720, 24584221560, 112307200],[-66088502388145800, -397698533656320, -97151823122320, 703475454720, 24584221560, 112307200],[]⟩
def Q1 : Co := [425046590898310177993267200, -3834127672318843000627200, -526460918132564216012800, -7463648332653805158400, -27832997838286489600]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[161247587388739200],[284542487621886960, -26423948459422800, -22069994658240, 24542127417600, 362469733200, 1357162320],[123294900233147760, -26423948459422800, -22069994658240, 24542127417600, 362469733200, 1357162320],[-102140132984456040, -21596943893021280, -111865152894480, 17064893733120, 266230710360, 1017082080],[-102140132984456040, -21596943893021280, -111865152894480, 17064893733120, 266230710360, 1017082080],[]⟩
def Q2 : Co := [-741950743446598587797203200, 1864657340501691334176000, 826192230141987968544000, 12335467317232655174400, 46931746160989670400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[66088502388145800, 397698533656320, 97151823122320, -703475454720, -24584221560, -112307200],[225435033217603800, -4827004566401520, 89795158236240, 7477233684480, 96239022840, 340080240],[182747265707237760],[],[-89337627922835349, 1033573770420894, 41403017394616, -521176146358, -13629443371, -57949532],[-89337627922835349, 1033573770420894, 41403017394616, -521176146358, -13629443371, -57949532]⟩
def Q3 : Co := [-3190359862952305350591600, -715840181730598988358720, -65928136410998026738480, -891334569567305424320, -3257847640657977600]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[161247587388739200],[343994853095976960],[182747265707237760],[-42687767510366040, 4827004566401520, -89795158236240, -7477233684480, -96239022840, -340080240],[-225435033217603800, 4827004566401520, -89795158236240, -7477233684480, -96239022840, -340080240],[-123294900233147760, 26423948459422800, 22069994658240, -24542127417600, -362469733200, -1357162320]⟩
def Q4 : Co := [325777754461222447343078400, 2448736290857007041529600, -233923697242853225529600, -3938862942997124371200, -15619623592917369600]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [354744692255226240, 10749839159249280]=true := by decide +kernel
def W0 : Co := [89337627922835349, -1033573770420894, -41403017394616, 521176146358, 13629443371, 57949532]
def W2 : Co := [123294900233147760, -26423948459422800, -22069994658240, 24542127417600, 362469733200, 1357162320]
def W3 : Co := [66088502388145800, 397698533656320, 97151823122320, -703475454720, -24584221560, -112307200]
def W4 : Co := [70008902906622651, -4191129329636946, 34046352508536, 7659532992842, 107193801029, 394437908]
def W7 : Co := [36051630596310240, 21199245359364960, 14713329772160, -16361418278400, -241646488800, -904774880]
def W8 : Co := [59107454404283160, -21596943893021280, -111865152894480, 17064893733120, 266230710360, 1017082080]
def W9 : Co := [23400734877779760, 5224703100057840, 7356664886080, -8180709139200, -120823244400, -452387440]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W9),W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w4,w9,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w7+w9,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=354744692255226240) (β:=10749839159249280) (by decide) affine (f1.hold z.2.1)
end I100

namespace I102
def B : Int := 6222408
def P : Co := [3312, -4120, 55, 2]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[2442576, -4530, 1812],[5252880, -16396, 1064],[2810304, -11866, -748],[],[],[]⟩
def Q0 : Co := [325721496, -23041392]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3966468, -2265, 906],[8298960, 178482, 1812],[4332492, 180747, 906],[-2442576, 4530, -1812],[-2442576, 4530, -1812],[]⟩
def Q1 : Co := [-2365238934, -13954212]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[5490360],[9822852, 180747, 906],[4332492, 180747, 906],[-3966468, 2265, -906],[-3966468, 2265, -906],[]⟩
def Q2 : Co := [-2365238934, -13954212]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2442576, -4530, 1812],[6775068, 176217, 2718],[6222408],[],[-2810304, 11866, 748],[-2810304, 11866, 748]⟩
def Q3 : Co := [-2917716375, 16064286]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[5490360],[11712768],[6222408],[-552660, -176217, -2718],[-6775068, -176217, -2718],[-4332492, -180747, -906]⟩
def Q4 : Co := [7322472747, 34885530]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [11712768, 366024]=true := by decide +kernel
def W0 : Co := [2810304, -11866, -748]
def W2 : Co := [4332492, 180747, 906]
def W3 : Co := [2442576, -4530, 1812]
def W4 : Co := [1522188, 192613, 1654]
def W7 : Co := [1523892, 2265, -906]
def W8 : Co := [1523892, 2265, -906]
def W9 : Co := [1889916, -180747, -906]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W7,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,(plus W7 W8)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,w7,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w4,w9,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w9,w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=11712768) (β:=366024) (by decide) affine (f1.hold z.2.1)
end I102

namespace I103
def B : Int := 77114931964049894400000000
def P : Co := [48463099251300000000, -48372522490080000000, -634555563300000000, -835081963200000, 4873537980000, 14185584000, 14281200, 6240, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[14998264139203241220000000, -586640672336121894000000, -1548867867214397400000, 4309810534737540000, 18256563973662000, 21189133398200, 10106221260, 1722222],[82163173221697413330000000, -1811381763593651661000000, -3751871449500485100000, 14444466404380110000, 48235726660023000, 50863729827300, 22818221190, 3722673],[77114931964049894400000000],[],[],[]⟩
def Q0 : Co := [40458357666574250066477271000000, 95418247020827373652708200000, -359278379852266930850630000, -1077032386299302473092000, -1047660905585580872700, -440099531150148540, -68030671457817]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[59664453901201723320000000, 571588706177023086000000, -120298218535508400000, -3669940067536260000, -2594316725868000, 2109103668200, 2447331960, 582882],[59664453901201723320000000, 571588706177023086000000, -120298218535508400000, -3669940067536260000, -2594316725868000, 2109103668200, 2447331960, 582882],[44666189761998482100000000, 1158229378513144980000000, 1428569648678889000000, -7979750602273800000, -20850880699530000, -19080029730000, -7658889300, -1139340],[-14998264139203241220000000, 586640672336121894000000, 1548867867214397400000, -4309810534737540000, -18256563973662000, -21189133398200, -10106221260, -1722222],[-14998264139203241220000000, 586640672336121894000000, 1548867867214397400000, -4309810534737540000, -18256563973662000, -21189133398200, -10106221260, -1722222],[]⟩
def Q1 : Co := [-36401133741778943814066300000000, -38567312562287915351640000000, 222392034483356601954000000, 515119586684874926400000, 429093048772364490000, 158984698767660000, 22067625805200]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[68042587027102848000000000],[82163173221697413330000000, -1811381763593651661000000, -3751871449500485100000, 14444466404380110000, 48235726660023000, 50863729827300, 22818221190, 3722673],[67164909082494172110000000, -1224741091257529767000000, -2203003582286087700000, 10134655869642570000, 29979162686361000, 29674596429100, 12711999930, 2000451],[-14998264139203241220000000, 586640672336121894000000, 1548867867214397400000, -4309810534737540000, -18256563973662000, -21189133398200, -10106221260, -1722222],[-59664453901201723320000000, -571588706177023086000000, 120298218535508400000, 3669940067536260000, 2594316725868000, -2109103668200, -2447331960, -582882],[]⟩
def Q2 : Co := [76409433396282149074439388000000, 206105428793284731553077600000, -567276239964900844210240000, -2215555541584476624336000, -2457652332318588315600, -1136919693683232720, -189627956851176]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[68042587027102848000000000],[126829362983695895430000000, -653152385080506681000000, -2323301800821596100000, 6464715802106310000, 27384845960493000, 31783700097300, 15159331890, 2583333],[58786775956593047430000000, -653152385080506681000000, -2323301800821596100000, 6464715802106310000, 27384845960493000, 31783700097300, 15159331890, 2583333],[-23376397265104365900000000, 1158229378513144980000000, 1428569648678889000000, -7979750602273800000, -20850880699530000, -19080029730000, -7658889300, -1139340],[-82163173221697413330000000, 1811381763593651661000000, 3751871449500485100000, -14444466404380110000, -48235726660023000, -50863729827300, -22818221190, -3722673],[-14120586194594565330000000, 1811381763593651661000000, 3751871449500485100000, -14444466404380110000, -48235726660023000, -50863729827300, -22818221190, -3722673]⟩
def Q3 : Co := [-36401133741778943814066300000000, -38567312562287915351640000000, 222392034483356601954000000, 515119586684874926400000, 429093048772364490000, 158984698767660000, 22067625805200]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[68042587027102848000000000],[145157518991152742400000000],[77114931964049894400000000],[-5048241257647518930000000, 1811381763593651661000000, 3751871449500485100000, -14444466404380110000, -48235726660023000, -50863729827300, -22818221190, -3722673],[-82163173221697413330000000, 1811381763593651661000000, 3751871449500485100000, -14444466404380110000, -48235726660023000, -50863729827300, -22818221190, -3722673],[-58786775956593047430000000, 653152385080506681000000, 2323301800821596100000, -6464715802106310000, -27384845960493000, -31783700097300, -15159331890, -2583333]⟩
def Q4 : Co := [-44065523579298511512784059000000, -224389050689536274502505800000, 481770550850454571152870000, 2262348754514029244628000, 2647127140359440208300, 1259049827298061260, 213523376698593]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H3) (per H2)) [276706520576884915200000000, 453617246847352320000000]=true := by decide +kernel
def W0 : Co := [44666189761998482100000000, 1158229378513144980000000, 1428569648678889000000, -7979750602273800000, -20850880699530000, -19080029730000, -7658889300, -1139340]
def W1 : Co := [22498719320495690010000000, -2382970469770674747000000, -3631573230964976700000, 18114406471916370000, 50830043385891000, 48754626159100, 20370889230, 3139791]
def W2 : Co := [44666189761998482100000000, 1158229378513144980000000, 1428569648678889000000, -7979750602273800000, -20850880699530000, -19080029730000, -7658889300, -1139340]
def W5 : Co := [44666189761998482100000000, 1158229378513144980000000, 1428569648678889000000, -7979750602273800000, -20850880699530000, -19080029730000, -7658889300, -1139340]
def W6 : Co := [9950022881555722290000000, 1224741091257529767000000, 2203003582286087700000, -10134655869642570000, -29979162686361000, -29674596429100, -12711999930, -2000451]
def W8 : Co := [8378133125901124680000000, -571588706177023086000000, 120298218535508400000, 3669940067536260000, 2594316725868000, -2109103668200, -2447331960, -582882]
def W9 : Co := [44666189761998482100000000, 1158229378513144980000000, 1428569648678889000000, -7979750602273800000, -20850880699530000, -19080029730000, -7658889300, -1139340]
def L0 : Six Co := ⟨(plus W0 W1),W6,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],(plus W5 W8),[],W1,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,[],W5,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W6 W8),W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w5 : Rat) (w6 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z5 : 0≤w5) (z6 : 0≤w6) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5+w8,0,w1,w2,0⟩ (support c)+
    dot ⟨0,0,w9,0,w5,0⟩ (support d)+
    dot ⟨0,0,0,0,w6+w8,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 1 a e) (h8 : R 1 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h2 h5 h6 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W5) (val t W6) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=276706520576884915200000000) (β:=453617246847352320000000) (by decide) affine ((f3.hold z.2.2.2.1).add (f2.hold z.2.2.1))
end I103

end Quint05
