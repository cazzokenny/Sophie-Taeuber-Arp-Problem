import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I219
def B : Int := 49128789600000000
def P : Co := [243284512768, -480770476032, -30196583680, 480760960, 3033120, 5408, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[54365315811992064, -2508517886244480, 31098917773440, 195556992840, 337677120, 181764],[54365315811992064, -2508517886244480, 31098917773440, 195556992840, 337677120, 181764],[20946104847968256, -10034071544977920, 124395671093760, 782227971360, 1350708480, 727056],[],[],[]⟩
def Q0 : Co := [16053677930395415946240, -161762324497129635840, -1007677179168168960, -1685288354365440, -881017378560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[77311474352031744, 10034071544977920, -124395671093760, -782227971360, -1350708480, -727056],[98257579200000000],[49128789600000000],[-39073623720130560, -2566199896742400, 45797913072000, 279361564800, 489946800, 268965],[-75893879880011776, 9014908947397120, -109129700069760, -689107449760, -1187392880, -637401],[-20946104847968256, 10034071544977920, -124395671093760, -782227971360, -1350708480, -727056]⟩
def Q1 : Co := [-13940246194695810734080, 66908532527069281280, 461066955466856320, 726680807572480, 351177056520]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[39073623720130560, 2566199896742400, -45797913072000, -279361564800, -489946800, -268965],[88202413320130560, 2566199896742400, -45797913072000, -279361564800, -489946800, -268965],[49128789600000000],[],[-36820256159881216, 11581108844139520, -154927613141760, -968469014560, -1677339680, -906366],[-36820256159881216, 11581108844139520, -154927613141760, -968469014560, -1677339680, -906366]⟩
def Q2 : Co := [-19989138093171506534400, 295347584095539686400, 1782915764128425600, 3038409268454400, 1625204874600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[54947775032043520, 1019162597580800, -15265971024000, -93120521600, -163315600, -89655],[75893879880011776, -9014908947397120, 109129700069760, 689107449760, 1187392880, 637401],[36820256159881216, -11581108844139520, 154927613141760, 968469014560, 1677339680, 906366],[],[-20946104847968256, 10034071544977920, -124395671093760, -782227971360, -1350708480, -727056],[-20946104847968256, 10034071544977920, -124395671093760, -782227971360, -1350708480, -727056]⟩
def Q3 : Co := [1822028427076485376000, -38731467628349696000, -228628361258944000, -394513367296000, -214347174000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[98257579200000000],[98257579200000000],[20946104847968256, -10034071544977920, 124395671093760, 782227971360, 1350708480, 727056],[-33419210964023808, -7525553658733440, 93296753320320, 586670978520, 1013031360, 545292],[-54365315811992064, 2508517886244480, -31098917773440, -195556992840, -337677120, -181764],[]⟩
def Q4 : Co := [16053677930395415946240, -161762324497129635840, -1007677179168168960, -1685288354365440, -881017378560]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [125769701376000000, 491287896000000]=true := by decide +kernel
def W2 : Co := [12308533440118784, 11581108844139520, -154927613141760, -968469014560, -1677339680, -906366]
def W3 : Co := [33419210964023808, 7525553658733440, -93296753320320, -586670978520, -1013031360, -545292]
def W4 : Co := [15874151311912960, -1547037299161600, 30531942048000, 186241043200, 326631200, 179310]
def W5 : Co := [39073623720130560, 2566199896742400, -45797913072000, -279361564800, -489946800, -268965]
def W6 : Co := [20946104847968256, -10034071544977920, 124395671093760, 782227971360, 1350708480, 727056]
def W7 : Co := [22363699319988224, 9014908947397120, -109129700069760, -689107449760, -1187392880, -637401]
def W9 : Co := [21528564068019712, -6506391061152640, 78030782296320, 493550456920, 849715760, 455637]
def L0 : Six Co := ⟨[],W6,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W2,W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],[],[],[],W5⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W4,W5,[],[],(plus W3 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W9),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 5 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2,w4,w7⟩ (support b)+
    dot ⟨w2,0,0,0,0,w5⟩ (support c)+
    dot ⟨0,w4,w5,0,0,w3+w9⟩ (support d)+
    dot ⟨0,0,w7+w9,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 5 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=125769701376000000) (β:=491287896000000) (by decide) affine (f3.hold z.2.2.2.1)
end I219

namespace I220
def B : Int := 26132000
def P : Co := [281929, -924432, 21326, 1152, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[23941817, 184653, -7821, -81],[32702549, -553959, 23463, 243],[8760732, -738612, 31284, 324],[],[],[]⟩
def Q0 : Co := [346428720, -3797280, -58320]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[43503268, 738612, -31284, -324],[52264000],[26132000],[-14526122, 123102, -5214, -54],[-40658122, 123102, -5214, -54],[-8760732, 738612, -31284, -324]⟩
def Q1 : Co := [-230952480, 2531520, 38880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[31897390, 615510, -26070, -270],[40658122, -123102, 5214, 54],[15522352, 643568, 83424, 864],[],[-8760732, 738612, -31284, -324],[-8760732, 738612, -31284, -324]⟩
def Q2 : Co := [-854552000, -42192000, -648000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[25135770, -766670, -78210, -810],[40658122, -123102, 5214, 54],[26132000],[],[-15522352, -643568, -83424, -864],[-15522352, -643568, -83424, -864]⟩
def Q3 : Co := [392647040, 47255040, 725760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[52264000],[52264000],[8760732, -738612, 31284, 324],[-23941817, -184653, 7821, 81],[-23941817, -184653, 7821, 81],[]⟩
def Q4 : Co := [346428720, -3797280, -58320]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [70556400, 2613200]=true := by decide +kernel
def W1 : Co := [23941817, 184653, -7821, -81]
def W2 : Co := [6761620, 1382180, 52140, 540]
def W4 : Co := [10609648, -643568, -83424, -864]
def W5 : Co := [25135770, -766670, -78210, -810]
def W6 : Co := [8760732, -738612, 31284, 324]
def W7 : Co := [11605878, 123102, -5214, -54]
def W8 : Co := [7955573, 430857, -18249, -189]
def L0 : Six Co := ⟨W6,[],W1,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],[],(plus W2 W4),W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W2,W5,[],[],(plus W1 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W4,[],[],[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 2 a c) (h2 : R 4 b c) (h4 : R 4 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w6,0,w1,0,0,0⟩ (support a)+
    dot ⟨0,0,0,0,w2+w4,w7⟩ (support b)+
    dot ⟨0,w2,w5,0,0,w1+w8⟩ (support c)+
    dot ⟨0,w4,0,0,0,w5⟩ (support d)+
    dot ⟨0,0,w7+w8,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 2 a c) (h2 : R 4 b c) (h4 : R 4 b d) (h5 : R 2 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h1 h2 h4 h5 h6 h7 h8
      (val t W1) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=70556400) (β:=2613200) (by decide) affine (f2.hold z.2.2.1)
end I220

namespace I221
def B : Int := 26132000
def P : Co := [281929, -924432, 21326, 1152, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[28322183, -184653, 7821, 81],[28322183, -184653, 7821, 81],[8760732, -738612, 31284, 324],[],[],[]⟩
def Q0 : Co := [346428720, -3797280, -58320]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[43503268, 738612, -31284, -324],[52264000],[26132000],[-14526122, 123102, -5214, -54],[-40658122, 123102, -5214, -54],[-8760732, 738612, -31284, -324]⟩
def Q1 : Co := [-230952480, 2531520, 38880]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[31897390, 615510, -26070, -270],[40658122, -123102, 5214, 54],[15522352, 643568, 83424, 864],[],[-8760732, 738612, -31284, -324],[-8760732, 738612, -31284, -324]⟩
def Q2 : Co := [-854552000, -42192000, -648000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[25135770, -766670, -78210, -810],[40658122, -123102, 5214, 54],[26132000],[],[-15522352, -643568, -83424, -864],[-15522352, -643568, -83424, -864]⟩
def Q3 : Co := [392647040, 47255040, 725760]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[52264000],[52264000],[8760732, -738612, 31284, 324],[-19561451, -553959, 23463, 243],[-28322183, 184653, -7821, -81],[]⟩
def Q4 : Co := [346428720, -3797280, -58320]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [70556400, 2613200]=true := by decide +kernel
def W1 : Co := [19561451, 553959, -23463, -243]
def W2 : Co := [6761620, 1382180, 52140, 540]
def W4 : Co := [10609648, -643568, -83424, -864]
def W5 : Co := [25135770, -766670, -78210, -810]
def W6 : Co := [8760732, -738612, 31284, 324]
def W7 : Co := [11605878, 123102, -5214, -54]
def W8 : Co := [12335939, 61551, -2607, -27]
def L0 : Six Co := ⟨[],W6,W1,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],[],(plus W2 W4),W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W2,W5,[],[],(plus W1 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W4,[],[],[],W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 2 a c) (h2 : R 4 b c) (h4 : R 4 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w6,w1,0,0,0⟩ (support a)+
    dot ⟨0,0,0,0,w2+w4,w7⟩ (support b)+
    dot ⟨0,w2,w5,0,0,w1+w8⟩ (support c)+
    dot ⟨0,w4,0,0,0,w5⟩ (support d)+
    dot ⟨0,0,w7+w8,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 2 a c) (h2 : R 4 b c) (h4 : R 4 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h1 h2 h4 h5 h6 h7 h8
      (val t W1) (val t W2) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=70556400) (β:=2613200) (by decide) affine (f2.hold z.2.2.1)
end I221

end Pan04
