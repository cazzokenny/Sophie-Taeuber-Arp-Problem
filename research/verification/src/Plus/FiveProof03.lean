import Plus.FivePrice
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e : Box}
open Mixed
namespace C11
def B : Int := 84000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-39520030982406696, 909148943268, 17080002, 51],[13110486175601472, 2994843577824, 56263536, 168],[84000000000000000],[84000000000000000],[84000000000000000],[44479969017593304, 909148943268, 17080002, 51]⟩
def Q0 : Co := [-2899196543960640, -25683577920, -55440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4165124117067648, -803437614784, 37509024, 112],[13110486175601472, 2994843577824, 56263536, 168],[52630517158008168, 2085694634556, 39183534, 117],[39520030982406696, -909148943268, -17080002, -51],[84000000000000000],[84000000000000000]⟩
def Q1 : Co := [511221763850560, 18419535680, 39760]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[84000000000000000],[13110486175601472, 2994843577824, 56263536, 168],[8945362058533824, 3798281192608, 18754512, 56],[-4165124117067648, 803437614784, -37509024, -112],[79834875882932352, 803437614784, -37509024, -112],[84000000000000000]⟩
def Q2 : Co := [-4991798240880640, -58112337920, -125440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[84000000000000000],[84000000000000000],[59722378456099632, -748710894456, -14065884, -42],[-24277621543900368, -748710894456, -14065884, -42],[-13110486175601472, -2994843577824, -56263536, -168],[70889513824398528, -2994843577824, -56263536, -168]⟩
def Q3 : Co := [3689886510495360, 32688190080, 70560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[24277621543900368, 748710894456, 14065884, 42],[84000000000000000],[84000000000000000],[70889513824398528, -2994843577824, -56263536, -168],[-13110486175601472, -2994843577824, -56263536, -168],[11167135368298896, -2246132683368, -42197652, -126]⟩
def Q4 : Co := [3689886510495360, 32688190080, 70560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [265725600000000000,8400000000000]=true := by decide +kernel
def W0 : Co := [97110486175601472, 2994843577824, 56263536, 168]
def W1 : Co := []
def W2 : Co := [92945362058533824, 3798281192608, 18754512, 56]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [59722378456099632, -748710894456, -14065884, -42]
def W6 : Co := [31369482841991832, -2085694634556, -39183534, -117]
def W7 : Co := [43685155099474344, -1712586558052, 20429022, 61]
def W8 : Co := [20112497426832720, 1552148509240, -23443140, -70]
def W9 : Co := [70889513824398528, -2994843577824, -56263536, -168]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],(plus W5 W8),[],(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],(plus (plus W6 W7) W8),[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5+w8,0,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,w6+w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=8400000000000) (α:=265725600000000000) (by decide) affine f2 z.2.2.1
end C11
namespace C12
def B : Int := 84000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-39520030982406696, 909148943268, 17080002, 51],[13110486175601472, 2994843577824, 56263536, 168],[84000000000000000],[84000000000000000],[84000000000000000],[44479969017593304, 909148943268, 17080002, 51]⟩
def Q0 : Co := [-2899196543960640, -25683577920, -55440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[4165124117067648, -803437614784, 37509024, 112],[13110486175601472, 2994843577824, 56263536, 168],[52630517158008168, 2085694634556, 39183534, 117],[39520030982406696, -909148943268, -17080002, -51],[84000000000000000],[84000000000000000]⟩
def Q1 : Co := [511221763850560, 18419535680, 39760]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[84000000000000000],[13110486175601472, 2994843577824, 56263536, 168],[8945362058533824, 3798281192608, 18754512, 56],[-4165124117067648, 803437614784, -37509024, -112],[79834875882932352, 803437614784, -37509024, -112],[84000000000000000]⟩
def Q2 : Co := [-4991798240880640, -58112337920, -125440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[84000000000000000],[84000000000000000],[24277621543900368, 748710894456, 14065884, 42],[11167135368298896, -2246132683368, -42197652, -126],[-13110486175601472, -2994843577824, -56263536, -168],[70889513824398528, -2994843577824, -56263536, -168]⟩
def Q3 : Co := [3689886510495360, 32688190080, 70560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[59722378456099632, -748710894456, -14065884, -42],[84000000000000000],[84000000000000000],[70889513824398528, -2994843577824, -56263536, -168],[-13110486175601472, -2994843577824, -56263536, -168],[-24277621543900368, -748710894456, -14065884, -42]⟩
def Q4 : Co := [3689886510495360, 32688190080, 70560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [265725600000000000,8400000000000]=true := by decide +kernel
def W0 : Co := [97110486175601472, 2994843577824, 56263536, 168]
def W1 : Co := []
def W2 : Co := [92945362058533824, 3798281192608, 18754512, 56]
def W3 : Co := []
def W4 : Co := [15332259485366544, -3049570298152, -4688628, -14]
def W5 : Co := [79834875882932352, 803437614784, -37509024, -112]
def W6 : Co := [31369482841991832, -2085694634556, -39183534, -117]
def W7 : Co := [28352895614107800, 1336983740100, 25117650, 75]
def W8 : Co := []
def W9 : Co := [70889513824398528, -2994843577824, -56263536, -168]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,W3,(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W6 W7),(plus W8 W9)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,w3,w4+w5,0⟩ (support d)+
    dot ⟨0,0,0,0,w6+w7,w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=8400000000000) (α:=265725600000000000) (by decide) affine f2 z.2.2.1
end C12
namespace C13
def B : Int := 10000
def P : Co := [516, -15492, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[-4500],[1000],[10000],[10000],[10000],[5500]⟩
def Q0 : Co := [0]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1000],[1000],[5500],[4500],[10000],[10000]⟩
def Q1 : Co := [0]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10000],[2254, 1],[],[-1000],[9000],[10000]⟩
def Q2 : Co := [-5]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10000],[10000],[7746, -1],[-2254, -1],[-2254, -1],[7746, -1]⟩
def Q3 : Co := [10]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2254, 1],[10000],[10000],[9000],[-1000],[]⟩
def Q4 : Co := [-5]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H4) [30254,1]=true := by decide +kernel
def W0 : Co := [11000]
def W1 : Co := []
def W2 : Co := [10000]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [7746, -1]
def W6 : Co := [4500]
def W7 : Co := [5500]
def W8 : Co := [1254, 1]
def W9 : Co := [7746, -1]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],(plus W6 W7),W8⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,w6+w7,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=1) (α:=30254) (by decide) affine f4 z.2.2.2.2
end C13
namespace C14
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-997017928252585824, -5562806126608, 88794488, -556],[115730948681379648, -22324088010784, 1042215024, 3112],[2334000000000000000],[2334000000000000000],[2334000000000000000],[1336982071747414176, -5562806126608, 88794488, -556]⟩
def Q0 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[364284223022069472, 83213867983824, 1563322536, 4668],[115730948681379648, -22324088010784, 1042215024, 3112],[1112748876933965472, -16761281884176, 953420536, 3668],[997017928252585824, 5562806126608, -88794488, 556],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[674571055755517368, 20803466995956, 390830634, 1167],[310286832733447896, -62410400987868, -1172491902, -3501],[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000]⟩
def Q2 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[1969715776977930528, -83213867983824, -1563322536, -4668],[-364284223022069472, -83213867983824, -1563322536, -4668],[-674571055755517368, -20803466995956, -390830634, -1167],[1659428944244482632, -20803466995956, -390830634, -1167]⟩
def Q3 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000],[2334000000000000000],[2218269051318620352, 22324088010784, -1042215024, -3112],[-115730948681379648, 22324088010784, -1042215024, -3112],[248553274340689824, 105537955994608, 521107512, 1556]⟩
def Q4 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H4) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def W1 : Co := []
def W2 : Co := [2085446725659310176, -105537955994608, -521107512, -1556]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W6 : Co := [1221251123066034528, 16761281884176, -953420536, -3668]
def W7 : Co := [1361302151274655296, 88776674110432, 1474528048, 5224]
def W8 : Co := [558840107074137720, 43127555006740, -651384390, -1945]
def W9 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,(plus W4 W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],(plus (plus W1 W2) W8),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],(plus W6 W7),[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5,0,w1+w2+w8,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
    dot ⟨w8+w9,0,0,0,w6+w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=233400000000000) (α:=7383375600000000000) (by decide) affine f4 z.2.2.2.2
end C14
namespace C15
def B : Int := 131926858519470675840000000000000000000000000
def P : Co := [1900057928480233470016572424566561, -3044395919164902849325135677919272, 323005441575054406134436214588, -11371102925856805511808344, 120177045033931605670, 1168072640499816, -25241605252, 9368, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-44777484103105134875041550495631935393973141, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449],[-12265575637808891751212563290708478702765293, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[119661282881661784088787436709291521297234707, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]⟩
def Q0 : Co := [-75848499549754908844407729715277815454084130429491670, -43207481852532767506383421517050331899702132444620, 1720270435630453625569237335155730752289006950, -613891105271114379357664013961297159400, -286124554629899458298627661978091050, 544170992789928097359990596980, 11242094220418810049568730]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[25308616980594179106951911803812672520845870, 101900461909134648117374945007570523046790, -6147528136387939686003034813715499530, 98885218456681124911237404055950, 414480543610237287337049450, -18197841482666065121230, 30663008554690290, 776735104570],[44777484103105134875041550495631935393973141, -80853170433788348268231762192481055659503, 5958148948076128285055933589119863921, -105881103121660112600692199832915, -421857186357060195636870865, 18953385237386882652611, -23468249171502453, -755151696449],[32511908465296243123828987204923456691207848, 72998564810389116003088579377391588272216, -5768769759764316884108832364524228312, 112876987786639100290146995609880, 429233829103883103936692280, -19708928992107700183992, 16273489788314616, 733568288328],[44777484103105134875041550495631935393973141, -80853170433788348268231762192481055659503, 5958148948076128285055933589119863921, -105881103121660112600692199832915, -421857186357060195636870865, 18953385237386882652611, -23468249171502453, -755151696449],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000]⟩
def Q1 : Co := [-29038900712572572445126354059012347711776227695211570, 111572603602230243026805314836262865954731127673980, -4232055271599118977890128410737839131505251550, 1283660114799109377991877960443244222600, 704065984903419887149694613613590450, -1450294183655164176287942132420, -28354375194974065713363170]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[131926858519470675840000000000000000000000000],[44777484103105134875041550495631935393973141, -80853170433788348268231762192481055659503, 5958148948076128285055933589119863921, -105881103121660112600692199832915, -421857186357060195636870865, 18953385237386882652611, -23468249171502453, -755151696449],[19468867122510955768089638691819262873127271, -182753632342922996385606707200051578706293, 12105677084464067971058968402835363451, -204766321578341237511929603888865, -836337729967297482973920315, 37151226720052947773841, -54131257726192743, -1531886801019],[-25308616980594179106951911803812672520845870, -101900461909134648117374945007570523046790, 6147528136387939686003034813715499530, -98885218456681124911237404055950, -414480543610237287337049450, 18197841482666065121230, -30663008554690290, -776735104570],[106618241538876496733048088196187327479154130, -101900461909134648117374945007570523046790, 6147528136387939686003034813715499530, -98885218456681124911237404055950, -414480543610237287337049450, 18197841482666065121230, -30663008554690290, -776735104570],[131926858519470675840000000000000000000000000]⟩
def Q2 : Co := [78964596365291013318442674368944551505468252038619800, -40881570315005055374144627721202214405820394057200, 1138460394791654192033749073051560272296717000, -224992366598223900215157104779868164000, -195220433385659434416395857134663000, 568801053216621090108564038800, 8882115432432113301143800]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[119661282881661784088787436709291521297234707, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[-12265575637808891751212563290708478702765293, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777],[-44777484103105134875041550495631935393973141, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449],[87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]⟩
def Q3 : Co := [-75848499549754908844407729715277815454084130429491670, -43207481852532767506383421517050331899702132444620, 1720270435630453625569237335155730752289006950, -613891105271114379357664013961297159400, -286124554629899458298627661978091050, 544170992789928097359990596980, 11242094220418810049568730]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[12265575637808891751212563290708478702765293, -153851735244177464271320341569872643931719, 11726918707840445169164765953644092233, -218758090908299212890839195442795, -851091015460943299573563145, 38662314229494582836603, -39741738959817069, -1488719984777],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[131926858519470675840000000000000000000000000],[12265575637808891751212563290708478702765293, -153851735244177464271320341569872643931719, 11726918707840445169164765953644092233, -218758090908299212890839195442795, -851091015460943299573563145, 38662314229494582836603, -39741738959817069, -1488719984777],[-32511908465296243123828987204923456691207848, -72998564810389116003088579377391588272216, 5768769759764316884108832364524228312, -112876987786639100290146995609880, -429233829103883103936692280, 19708928992107700183992, -16273489788314616, -733568288328]⟩
def Q4 : Co := [101771303446791376815499139120623427114476236515575110, 15723930417840347360106155919040012250493531272460, -346945994453442465282095332625182645369479350, 169114462341343280938607172259218260200, 63403557742038463863956567477254650, -206848855141313108540603100340, -3011928678295667686918090]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [411229210691042043660864000000000000000000000,13192685851947067584000000000000000000000]=true := by decide +kernel
def W0 : Co := [119661282881661784088787436709291521297234707, 153851735244177464271320341569872643931719, -11726918707840445169164765953644092233, 218758090908299212890839195442795, 851091015460943299573563145, -38662314229494582836603, 39741738959817069, 1488719984777]
def W1 : Co := []
def W2 : Co := [151395725641981631608089638691819262873127271, -182753632342922996385606707200051578706293, 12105677084464067971058968402835363451, -204766321578341237511929603888865, -836337729967297482973920315, 37151226720052947773841, -54131257726192743, -1531886801019]
def W3 : Co := []
def W4 : Co := [13043041342785287355739348513104193818080577, 255752197153312112388695286577443166978509, -17874446844228384855167800767359591763, 317643309364980337802076599498745, 1265571559071180586910612595, -56860155712160647957833, 70404747514507359, 2265455089347]
def W5 : Co := [106618241538876496733048088196187327479154130, -101900461909134648117374945007570523046790, 6147528136387939686003034813715499530, -98885218456681124911237404055950, -414480543610237287337049450, 18197841482666065121230, -30663008554690290, -776735104570]
def W6 : Co := [87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]
def W7 : Co := [57043059740914026626254113786340414096738434, -234704905677965812539552103762353699591222, 17685067655916573454220699542763956154, -324639194029959325491531395275710, -1272948201818003495210434010, 57615699466881465489214, -63209988131319522, -2243871681226]
def W8 : Co := []
def W9 : Co := [87149374416365540964958449504368064606026859, 80853170433788348268231762192481055659503, -5958148948076128285055933589119863921, 105881103121660112600692199832915, 421857186357060195636870865, -18953385237386882652611, 23468249171502453, 755151696449]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,W8,(plus W1 W2),[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),(plus W4 W5),[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],W6,(plus W7 W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,w5,w8,w1+w2,0,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4+w5,0⟩ (support d)+
    dot ⟨w9,0,0,0,w6,w7+w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
    exact pay h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=13192685851947067584000000000000000000000) (α:=411229210691042043660864000000000000000000000) (by decide) affine f1 z.2.1
end C15
end Five
