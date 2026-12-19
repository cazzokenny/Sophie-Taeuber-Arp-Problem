import Plus.FivePrice
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e : Box}
open Mixed
namespace C56
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[310286832733447896, -62410400987868, -1172491902, -3501],[674571055755517368, 20803466995956, 390830634, 1167],[2334000000000000000],[2334000000000000000],[1969715776977930528, -83213867983824, -1563322536, -4668]⟩
def Q0 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2218269051318620352, 22324088010784, -1042215024, -3112],[-115730948681379648, 22324088010784, -1042215024, -3112],[248553274340689824, 105537955994608, 521107512, 1556],[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[112116597406724352, 5599237878784, -432313024, -2112],[227847546088104000, -16724850132000, 609902000, 1000],[115730948681379648, -22324088010784, 1042215024, 3112],[2334000000000000000]⟩
def Q2 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2221883402593275648, -5599237878784, 432313024, 2112],[2334000000000000000],[2334000000000000000],[364284223022069472, 83213867983824, 1563322536, 4668],[115730948681379648, -22324088010784, 1042215024, 3112],[-112116597406724352, -5599237878784, 432313024, 2112]⟩
def Q3 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000],[2334000000000000000],[1659428944244482632, -20803466995956, -390830634, -1167],[-674571055755517368, -20803466995956, -390830634, -1167]⟩
def Q4 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [2218269051318620352, 22324088010784, -1042215024, -3112]
def W1 : Co := []
def W2 : Co := [2446116597406724352, 5599237878784, -432313024, -2112]
def W3 : Co := [426017781414827544, -84734488998652, -130276878, -389]
def W4 : Co := [136436676933965472, 99938718115824, 953420536, 3668]
def W5 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def W6 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W7 : Co := []
def W8 : Co := []
def W9 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],W6,[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,(plus W1 W8),W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],[],(plus W6 W7)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,w6,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1+w8,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
    dot ⟨w8+w9,0,0,0,0,w6+w7⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=233400000000000) (α:=7383375600000000000) (by decide) affine f1 z.2.1
end C56
namespace C57
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[310286832733447896, -62410400987868, -1172491902, -3501],[674571055755517368, 20803466995956, 390830634, 1167],[2334000000000000000],[2334000000000000000],[1969715776977930528, -83213867983824, -1563322536, -4668]⟩
def Q0 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2218269051318620352, 22324088010784, -1042215024, -3112],[-115730948681379648, 22324088010784, -1042215024, -3112],[248553274340689824, 105537955994608, 521107512, 1556],[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[112116597406724352, 5599237878784, -432313024, -2112],[227847546088104000, -16724850132000, 609902000, 1000],[115730948681379648, -22324088010784, 1042215024, 3112],[2334000000000000000]⟩
def Q2 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2221883402593275648, -5599237878784, 432313024, 2112],[2334000000000000000],[2334000000000000000],[364284223022069472, 83213867983824, 1563322536, 4668],[115730948681379648, -22324088010784, 1042215024, 3112],[-112116597406724352, -5599237878784, 432313024, 2112]⟩
def Q3 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000],[2334000000000000000],[1659428944244482632, -20803466995956, -390830634, -1167],[-674571055755517368, -20803466995956, -390830634, -1167]⟩
def Q4 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [2218269051318620352, 22324088010784, -1042215024, -3112]
def W1 : Co := []
def W2 : Co := [2446116597406724352, 5599237878784, -432313024, -2112]
def W3 : Co := [426017781414827544, -84734488998652, -130276878, -389]
def W4 : Co := [136436676933965472, 99938718115824, 953420536, 3668]
def W5 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def W6 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W7 : Co := []
def W8 : Co := []
def W9 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],W6,[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],(plus W0 W7),[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W1,W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W7 W9),[],[],[],[],(plus W6 W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,w6,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0+w7,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w1,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
    dot ⟨w7+w9,0,0,0,0,w6+w8⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 2 a e) (h7 : R 3 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=233400000000000) (α:=7383375600000000000) (by decide) affine f1 z.2.1
end C57
namespace C58
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000],[2334000000000000000],[674571055755517368, 20803466995956, 390830634, 1167],[310286832733447896, -62410400987868, -1172491902, -3501]⟩
def Q0 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2218269051318620352, 22324088010784, -1042215024, -3112],[-115730948681379648, 22324088010784, -1042215024, -3112],[248553274340689824, 105537955994608, 521107512, 1556],[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[112116597406724352, 5599237878784, -432313024, -2112],[227847546088104000, -16724850132000, 609902000, 1000],[115730948681379648, -22324088010784, 1042215024, 3112],[2334000000000000000]⟩
def Q2 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2221883402593275648, -5599237878784, 432313024, 2112],[2334000000000000000],[2334000000000000000],[364284223022069472, 83213867983824, 1563322536, 4668],[115730948681379648, -22324088010784, 1042215024, 3112],[-112116597406724352, -5599237878784, 432313024, 2112]⟩
def Q3 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[-674571055755517368, -20803466995956, -390830634, -1167],[1659428944244482632, -20803466995956, -390830634, -1167],[2334000000000000000],[2334000000000000000],[1969715776977930528, -83213867983824, -1563322536, -4668]⟩
def Q4 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [558840107074137720, 43127555006740, -651384390, -1945]
def W1 : Co := []
def W2 : Co := [2446116597406724352, 5599237878784, -432313024, -2112]
def W3 : Co := [2085446725659310176, -105537955994608, -521107512, -1556]
def W4 : Co := [136436676933965472, 99938718115824, 953420536, 3668]
def W5 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def W6 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W7 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def W8 : Co := []
def W9 : Co := []
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],W6,[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],(plus W0 W7),[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,(plus W1 W8),W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,(plus W4 W9),W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W7 W8),(plus W6 W9),[],[],[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 3 c e) (h9 : R 4 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,w6,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0+w7,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1+w8,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3,w4+w9,w5⟩ (support d)+
    dot ⟨w7+w8,w6+w9,0,0,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=233400000000000) (α:=7383375600000000000) (by decide) affine f1 z.2.1
end C58
namespace C59
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000],[2334000000000000000],[674571055755517368, 20803466995956, 390830634, 1167],[310286832733447896, -62410400987868, -1172491902, -3501]⟩
def Q0 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2218269051318620352, 22324088010784, -1042215024, -3112],[-115730948681379648, 22324088010784, -1042215024, -3112],[248553274340689824, 105537955994608, 521107512, 1556],[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[112116597406724352, 5599237878784, -432313024, -2112],[227847546088104000, -16724850132000, 609902000, 1000],[115730948681379648, -22324088010784, 1042215024, 3112],[2334000000000000000]⟩
def Q2 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2221883402593275648, -5599237878784, 432313024, 2112],[2334000000000000000],[2334000000000000000],[364284223022069472, 83213867983824, 1563322536, 4668],[115730948681379648, -22324088010784, 1042215024, 3112],[-112116597406724352, -5599237878784, 432313024, 2112]⟩
def Q3 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-364284223022069472, -83213867983824, -1563322536, -4668],[-674571055755517368, -20803466995956, -390830634, -1167],[1659428944244482632, -20803466995956, -390830634, -1167],[2334000000000000000],[2334000000000000000],[1969715776977930528, -83213867983824, -1563322536, -4668]⟩
def Q4 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [558840107074137720, 43127555006740, -651384390, -1945]
def W1 : Co := []
def W2 : Co := [2446116597406724352, 5599237878784, -432313024, -2112]
def W3 : Co := [2085446725659310176, -105537955994608, -521107512, -1556]
def W4 : Co := [136436676933965472, 99938718115824, 953420536, 3668]
def W5 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def W6 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W7 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def W8 : Co := []
def W9 : Co := []
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],W6,[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],(plus W0 W7),[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W1,(plus W2 W8),[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W7 W9),(plus W6 W8),[],[],[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 4 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,w6,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0+w7,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1,w2+w8,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
    dot ⟨w7+w9,w6+w8,0,0,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 4 a e) (h7 : R 3 b e) (h8 : R 4 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=233400000000000) (α:=7383375600000000000) (by decide) affine f1 z.2.1
end C59
namespace C60
def B : Int := 10000
def P : Co := [516, -15492, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[-2254, -1],[7746, -1],[10000],[10000],[7746, -1],[-2254, -1]⟩
def Q0 : Co := [10]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[10000],[],[1000],[1000],[10000],[10000]⟩
def Q1 : Co := [0]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10000],[10000],[1000],[1000],[],[10000]⟩
def Q2 : Co := [0]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[9000],[10000],[10000],[2254, 1],[],[-1000]⟩
def Q3 : Co := [-5]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-1000],[],[2254, 1],[10000],[10000],[9000]⟩
def Q4 : Co := [-5]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [30254,1]=true := by decide +kernel
def W0 : Co := []
def W1 : Co := []
def W2 : Co := [11000]
def W3 : Co := [7746, -1]
def W4 : Co := []
def W5 : Co := [10000]
def W6 : Co := [7746, -1]
def W7 : Co := [10000]
def W8 : Co := []
def W9 : Co := [1254, 1]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],[],[],[],W6⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],(plus W0 W7),[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,(plus W1 W8),W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W3,(plus W4 W9),W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W7 W8),W9,W6,[],[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 3 c e) (h9 : R 4 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,0,0,0,w6⟩ (support a)+
    dot ⟨0,w2+w4,0,w0+w7,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1+w8,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3,w4+w9,w5⟩ (support d)+
    dot ⟨w7+w8,w9,w6,0,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 3 b e) (h8 : R 3 c e) (h9 : R 4 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=1) (α:=30254) (by decide) affine f3 z.2.2.2.1
end C60
end Five
