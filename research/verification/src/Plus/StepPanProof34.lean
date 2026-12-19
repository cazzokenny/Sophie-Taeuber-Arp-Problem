import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I139
def B : Int := 86136600000
def P : Co := [-17839277, 89823204, -846078, -124, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[38592412254, -1261559706, 589578, 3762],[77528299090, -1528355510, 982630, 6270],[77528299090, -1528355510, 982630, 6270],[],[],[]⟩
def Q0 : Co := [-24062387924520, 39051917520, 110076120]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[115166777836, -697478804, 393052, 2508],[115166777836, -697478804, 393052, 2508],[38935886836, -266795804, 393052, 2508],[-38592412254, 1261559706, -589578, -3762],[-38592412254, 1261559706, -589578, -3762],[]⟩
def Q1 : Co := [2651415616960, -14876920960, -41933760]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[133337313164, 266795804, -393052, -2508],[172273200000],[62380849393, -402445427, 419851, 2679],[-15147449697, 1125910083, -562779, -3591],[-77528299090, 1528355510, -982630, -6270],[-38935886836, 266795804, -393052, -2508]⟩
def Q2 : Co := [5116242733800, -2535838800, -7147800]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[109892350607, 402445427, -419851, -2679],[172273200000],[86136600000],[],[-77528299090, 1528355510, -982630, -6270],[-62380849393, 402445427, -419851, -2679]⟩
def Q3 : Co := [13643313956800, -6762236800, -19060800]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[172273200000],[172273200000],[38935886836, -266795804, 393052, 2508],[-76230891000, 430683000],[-115166777836, 697478804, -393052, -2508],[]⟩
def Q4 : Co := [2651415616960, -14876920960, -41933760]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [192084618000, 861366000]=true := by decide +kernel
def W0 : Co := [38935886836, -266795804, 393052, 2508]
def W1 : Co := [23444962557, -135649623, 26799, 171]
def W2 : Co := [37638478746, 830876706, -589578, -3762]
def W3 : Co := [15147449697, -1125910083, 562779, 3591]
def W5 : Co := [94744900910, 1528355510, -982630, -6270]
def W7 : Co := [38935886836, -266795804, 393052, 2508]
def W8 : Co := [57106422164, 697478804, -393052, -2508]
def L0 : Six Co := ⟨W0,(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,W2,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W1,(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w7,w2,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,0,w1,w2+w8⟩ (support c)+
    dot ⟨0,0,0,0,w3,w5⟩ (support d)+
    dot ⟨0,0,w8,0,w7,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=192084618000) (β:=861366000) (by decide) affine (f1.hold z.2.1)
end I139

namespace I140
def B : Int := 120
def P : Co := [-8, 52, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[72],[96],[96],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[140, 1],[204, -3],[64, -4],[-72],[-72],[]⟩
def Q1 : Co := [-80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[176, 4],[240],[120],[-72],[-136, 4],[-64, 4]⟩
def Q2 : Co := [160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[72],[192],[120],[],[-96],[-24]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[240],[240],[64, -4],[-140, -1],[-140, -1],[]⟩
def Q4 : Co := [-80]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [264, 12]=true := by decide +kernel
def W0 : Co := [24]
def W2 : Co := [68, 1]
def W3 : Co := [72]
def W4 : Co := [40, -4]
def W5 : Co := [56, 4]
def W7 : Co := [64, -4]
def W8 : Co := [36, 3]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,[],(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,0,w2+w8⟩ (support c)+
    dot ⟨w4+w5,0,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,w8,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
end I140

namespace I141
def B : Int := 126960
def P : Co := [896, -1140, 18, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[80776, 7636, 184],[96820, 2794, 64],[96820, 2794, 64],[],[],[]⟩
def Q0 : Co := [-6189760, -103040]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[147292, 5566, 115],[227516, -1426, 23],[80224, -6992, -92],[-80776, -7636, -184],[-80776, -7636, -184],[]⟩
def Q1 : Co := [11172480, 126960]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[173696, 6992, 92],[253920],[126960],[-34040, -644, -92],[-161000, -644, -92],[-80224, 6992, 92]⟩
def Q2 : Co := [-11003200, -169280]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[80776, 7636, 184],[161000, 644, 92],[126960],[],[-96820, -2794, -64],[-16044, 4842, 120]⟩
def Q3 : Co := [-5152000, 18400]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[253920],[253920],[80224, -6992, -92],[-147292, -5566, -115],[-147292, -5566, -115],[]⟩
def Q4 : Co := [11172480, 126960]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [279312, 12696]=true := by decide +kernel
def W0 : Co := [16044, -4842, -120]
def W2 : Co := [66516, -2070, -69]
def W3 : Co := [80776, 7636, 184]
def W4 : Co := [64180, -2150, 28]
def W5 : Co := [46736, 6992, 92]
def W7 : Co := [80224, -6992, -92]
def W8 : Co := [26404, 1426, -23]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W7,[],W2,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,(plus W2 W8)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W5,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,W7,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w7,0,w2,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2+w8⟩ (support c)+
    dot ⟨w4,w5,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,w8,w7,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 0 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=279312) (β:=12696) (by decide) affine (f2.hold z.2.2.1)
end I141

namespace I142
def B : Int := 14548092480000000
def P : Co := [9209837376, -246943594944, -8405318160, 105868320, 771340, 1556, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[10015126985972160, -1313932998952800, 9905875207200, 108501350000, 264943900, 194810],[11371700420455392, -474157213786800, 3443702248080, 38894395960, 95942270, 70957],[11371700420455392, -474157213786800, 3443702248080, 38894395960, 95942270, 70957],[],[],[]⟩
def Q0 : Co := [528871537655451878400, -2430813496888742400, -41270445649017600, -122131003094400, -103046697600]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[25468654825475712, -1177834499352000, 8240946022080, 99271227360, 249826920, 186852],[29096184960000000],[8508781956317184, 1051118424950400, -4911087651840, -80810982080, -219592960, -170936],[-10015126985972160, 1313932998952800, -9905875207200, -108501350000, -264943900, -194810],[-13642657120496448, 136098499600800, -1664929185120, -9230122640, -15116980, -7958],[-3627530134524288, -1177834499352000, 8240946022080, 99271227360, 249826920, 186852]⟩
def Q1 : Co := [54621602551847623680, -2005508912493742080, -8442753860856320, -11364859271680, -5066381120]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[20587403003682816, -1051118424950400, 4911087651840, 80810982080, 219592960, 170936],[29096184960000000],[14548092480000000],[-3975816462289344, 262814574002400, -4994787555360, -27690367920, -45350940, -23874],[-18523908942289344, 262814574002400, -4994787555360, -27690367920, -45350940, -23874],[-8508781956317184, -1051118424950400, 4911087651840, 80810982080, 219592960, 170936]⟩
def Q2 : Co := [771260895388155985920, -5642631627340331520, -62685946054222080, -132894993025920, -81618521280]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10015126985972160, -1313932998952800, 9905875207200, 108501350000, 264943900, 194810],[18523908942289344, -262814574002400, 4994787555360, 27690367920, 45350940, 23874],[14548092480000000],[],[-11371700420455392, 474157213786800, -3443702248080, -38894395960, -95942270, -70957],[-1356573434483232, -839775785166000, 6462172959120, 69606954040, 169001630, 123853]⟩
def Q3 : Co := [505155202914242903040, 2704028692786229760, -31135194817672960, -173946394663040, -189144463360]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[29096184960000000],[29096184960000000],[3627530134524288, 1177834499352000, -8240946022080, -99271227360, -249826920, -186852],[-10015126985972160, 1313932998952800, -9905875207200, -108501350000, -264943900, -194810],[-10015126985972160, 1313932998952800, -9905875207200, -108501350000, -264943900, -194810],[]⟩
def Q4 : Co := [-1859909238509698391040, 7374925343936586240, 143534340381768960, 440337250055040, 378876063360]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [35788307500800000, 145480924800000]=true := by decide +kernel
def W2 : Co := [10572276017710656, 262814574002400, -4994787555360, -27690367920, -45350940, -23874]
def W3 : Co := [10015126985972160, -1313932998952800, 9905875207200, 108501350000, 264943900, 194810]
def W4 : Co := [4881251821792896, -126716074401600, 3329858370240, 18460245280, 30233960, 15916]
def W5 : Co := [6039310523682816, -1051118424950400, 4911087651840, 80810982080, 219592960, 170936]
def W6 : Co := [1356573434483232, 839775785166000, -6462172959120, -69606954040, -169001630, -123853]
def W7 : Co := [15453527839503552, 136098499600800, -1664929185120, -9230122640, -15116980, -7958]
def W9 : Co := [2270956700041056, 338058714186000, -1778773062960, -29664273320, -80825290, -62999]
def L0 : Six Co := ⟨W6,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),W5,[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,(plus W6 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h9 : R 0 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w6,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2⟩ (support c)+
    dot ⟨w4+w9,w5,0,0,w3,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=35788307500800000) (β:=145480924800000) (by decide) affine (f1.hold z.2.1)
end I142

end Pan04
