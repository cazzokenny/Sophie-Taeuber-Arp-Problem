import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I16
def B : Int := 2040
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1224],[2244],[1020],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2788, 68],[2788, 68],[1564, 68],[-1224],[-1224],[]⟩
def Q1 : Co := [46240]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[3105, -15],[4080],[2040],[-1224],[-2788, -68],[-975, -15]⟩
def Q2 : Co := [-25840]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1224],[3264],[2040],[],[-1020],[-1020]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4080],[4080],[975, 15],[-1813, -53],[-2788, -68],[]⟩
def Q4 : Co := [-20400]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [4692, 204]=true := by decide +kernel
def W0 : Co := [1020]
def W2 : Co := [589, 53]
def W3 : Co := [1224]
def W4 : Co := [544, 68]
def W5 : Co := [476, -68]
def W7 : Co := [975, 15]
def W8 : Co := [1292, -68]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W7),[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W5,W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),[],[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2+w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,0,w5,w2,w8⟩ (support c)+
    dot ⟨w4+w5,0,0,0,0,w3⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
end I16

namespace I17
def B : Int := 1000
def P : Co := [-319, 582, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[600],[1100],[500],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1373, 3],[1609, -1],[1000],[-600],[-836, 4],[-236, 4]⟩
def Q1 : Co := [80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1764, 4],[2000],[1000],[-609, 1],[-1609, 1],[-236, 4]⟩
def Q2 : Co := [80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[600],[1600],[1000],[],[-500],[-500]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2000],[2000],[236, -4],[-600],[-600],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [2310, 10]=true := by decide +kernel
def W0 : Co := [264, 4]
def W2 : Co := [764, 4]
def W3 : Co := [600]
def W4 : Co := [500]
def W6 : Co := [236, -4]
def W7 : Co := [773, 3]
def W8 : Co := [391, 1]
def L0 : Six Co := ⟨(plus W0 W6),[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],(plus W0 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0+w6,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0+w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w2,w8⟩ (support c)+
    dot ⟨w4,0,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,w7+w8,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
    exact pay h0 h2 h3 h4 h6 h7 h8
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2310) (β:=10) (by decide) affine (f1.hold z.2.1)
end I17

namespace I18
def B : Int := 60
def P : Co := [-20, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[47],[47],[40],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[100, 2],[120],[60],[-54],[-74, 2],[-20, 2]⟩
def Q1 : Co := [40]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[54],[94],[40],[-7],[-47],[]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[54],[114],[60],[],[-40],[-40]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[120],[120],[20, -2],[-54],[-54],[]⟩
def Q4 : Co := [-40]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [132, 6]=true := by decide +kernel
def W1 : Co := [40]
def W2 : Co := [20, 2]
def W3 : Co := [7]
def W4 : Co := [20]
def W5 : Co := [47]
def W7 : Co := [46, 2]
def W8 : Co := [20, -2]
def L0 : Six Co := ⟨[],W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],(plus W2 W4),[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W2 W8),[],W5,[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 5 b e) (h8 : R 0 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨0,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2+w4,0,w7⟩ (support b)+
    dot ⟨w2+w8,0,w5,0,w1,0⟩ (support c)+
    dot ⟨w4,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,w7,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 5 b e) (h8 : R 0 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=132) (β:=6) (by decide) affine (f1.hold z.2.1)
end I18

namespace I19
def B : Int := 1478369648793600000000000000000000000
def P : Co := [246065095583312640153642644942241, -1377204564883836520815160270089816, -58347947937257312022112460868, 2901758123202760262347992, 237227386167497554470, 6076341209109528, 74158602492, 437736, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1330532683914240000000000000000000000],[1664055016439530430102506638391501857, -1639283029490650386183300340021053, -36510418786605021181113737427, 4212342057418038415410615, 215737028643920912595, 3925444168990521, 30867635871, 87309],[509424024939380990347056558655665555, -31970215129622043038967455868157095, -691387085155215028380949380105, 81551587385988872442580725, 3819528389142294748425, 62580904280445915, 444512757165, 1152535],[],[],[]⟩
def Q0 : Co := [541447530206861508265868737216862473560, 6668695475256568772615780443180672080, 5681492600777219673375994650600, -17112910613300530304688957600, -435856474256778785664600, -3845492216375609520, -11347064310760]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[2490684322759301076945385466394664317, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329],[2956739297587200000000000000000000000],[1478369648793600000000000000000000000],[-1330532683914240000000000000000000000],[-1796587658742138923054614533605335683, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329],[-466054974827898923054614533605335683, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329]⟩
def Q1 : Co := [518154182552710025241582054499867915290, -6911437200887595414893702548077057780, -6045898637571635859024271055850, 17743050367917020491581786600, 454667077328222987917350, 4036339141324127820, 11975559602410]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1330532683914240000000000000000000000],[2808902332707840000000000000000000000],[1478369648793600000000000000000000000],[-185685367645930430102506638391501857, 1639283029490650386183300340021053, 36510418786605021181113737427, -4212342057418038415410615, -215737028643920912595, -3925444168990521, -30867635871, -87309],[-1664055016439530430102506638391501857, 1639283029490650386183300340021053, 36510418786605021181113737427, -4212342057418038415410615, -215737028643920912595, -3925444168990521, -30867635871, -87309],[-333522332525290430102506638391501857, 1639283029490650386183300340021053, 36510418786605021181113737427, -4212342057418038415410615, -215737028643920912595, -3925444168990521, -30867635871, -87309]⟩
def Q2 : Co := [-27257564350056223870854171056343709110, -18964543387140824416659226238896980, -53084601157403052741004349850, 51782486602371910070610600, 1741846072398912271350, 20532439472752620, 76228614810]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1154630991500149439755450079735836302, 30330932100131392652784155528136042, 654876666368610007199835642678, -77339245328570834027170110, -3603791360498373835830, -58655460111455394, -413645121294, -1065226],[1664055016439530430102506638391501857, -1639283029490650386183300340021053, -36510418786605021181113737427, 4212342057418038415410615, 215737028643920912595, 3925444168990521, 30867635871, 87309],[1478369648793600000000000000000000000],[],[-509424024939380990347056558655665555, 31970215129622043038967455868157095, 691387085155215028380949380105, -81551587385988872442580725, -3819528389142294748425, -62580904280445915, -444512757165, -1152535],[-509424024939380990347056558655665555, 31970215129622043038967455868157095, 691387085155215028380949380105, -81551587385988872442580725, -3819528389142294748425, -62580904280445915, -444512757165, -1152535]⟩
def Q3 : Co := [-514189965856805284395014566160518764450, -6649730931869427948199121216941775100, -5628407999619816620634990300750, 17061128126698158394618347000, 434114628184379873393250, 3824959776902856900, 11270835695950]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2956739297587200000000000000000000000],[2956739297587200000000000000000000000],[466054974827898923054614533605335683, 30828080788335156114845255641476393, 667046805964145014260206888487, -78743359347710180165640315, -3675703703379680806695, -59963941501118901, -423934333251, -1094329],[-1330532683914240000000000000000000000],[-1330532683914240000000000000000000000],[]⟩
def Q4 : Co := [-518154182552710025241582054499867915290, 6911437200887595414893702548077057780, 6045898637571635859024271055850, -17743050367917020491581786600, -454667077328222987917350, -4036339141324127820, -11975559602410]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H1) (per H3)) [6610825558510341120000000000000000000, 147836964879360000000000000000000]=true := by decide +kernel
def W1 : Co := [175901692414090560244549920264163698, -30330932100131392652784155528136042, -654876666368610007199835642678, 77339245328570834027170110, 3603791360498373835830, 58655460111455394, 413645121294, 1065226]
def W2 : Co := [1012314673965701076945385466394664317, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329]
def W3 : Co := [1154630991500149439755450079735836302, 30330932100131392652784155528136042, 654876666368610007199835642678, -77339245328570834027170110, -3603791360498373835830, -58655460111455394, -413645121294, -1065226]
def W5 : Co := [968945623854219009652943441344334445, 31970215129622043038967455868157095, 691387085155215028380949380105, -81551587385988872442580725, -3819528389142294748425, -62580904280445915, -444512757165, -1152535]
def W6 : Co := [333522332525290430102506638391501857, -1639283029490650386183300340021053, -36510418786605021181113737427, 4212342057418038415410615, 215737028643920912595, 3925444168990521, 30867635871, 87309]
def W7 : Co := [1160151638845061076945385466394664317, -30828080788335156114845255641476393, -667046805964145014260206888487, 78743359347710180165640315, 3675703703379680806695, 59963941501118901, 423934333251, 1094329]
def W8 : Co := [132532642302608492952107895213833826, 32467363817825806501028555981497446, 703557224750750035441320625914, -82955701405128218581050930, -3891440732023601719290, -63889385670109422, -454801969122, -1181638]
def L0 : Six Co := ⟨W6,W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W2,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W2 W8),[],[],[],(plus W1 W5),[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,(plus W6 W8),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 0 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w6,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2,0,w7⟩ (support b)+
    dot ⟨w2+w8,0,0,0,w1+w5,0⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,w7,w6+w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 0 c e) : False := by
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
    exact pay h1 h2 h3 h5 h6 h7 h8
      (val t W1) (val t W2) (val t W3) (val t W5) (val t W6) (val t W7) (val t W8)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=6610825558510341120000000000000000000) (β:=147836964879360000000000000000000) (by decide) affine ((f1.hold z.2.1).add (f3.hold z.2.2.2.1))
end I19

end Pan04
