import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I6
def B : Int := 7700659894124256604800000
def P : Co := [19560572015625, -25206506471250, 164998943775, 41162340, -1171209, -498, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[2760732019121273923455000, -96688393627357860258600, 194882479593101178480, 1015466646129406128, 210615727026936, -812146914312],[6404962910693007930408750, 227678853570325009990950, -437542932213181705620, -2368120714064972244, -508305856842938, 1921024371086],[3644230891571734006953750, 324367247197682870249550, -632425411806282884100, -3383587360194378372, -718921583869874, 2733171285398],[],[],[]⟩
def Q0 : Co := [-702211058355061156930048629550936800, 39177980157441010233295640465925120, 95171419891216673572783804458816, 1839058766678183698990893312, -75471045274553045695749984]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[6794699906580226416000000],[7402884085474082655847500, -54620498452717294424700, 109276075300967563800, 658434307138761768, 237231462918556, -582353386412],[3644230891571734006953750, 324367247197682870249550, -632425411806282884100, -3383587360194378372, -718921583869874, 2733171285398],[-2760732019121273923455000, 96688393627357860258600, -194882479593101178480, -1015466646129406128, -210615727026936, 812146914312],[-2760732019121273923455000, 96688393627357860258600, -194882479593101178480, -1015466646129406128, -210615727026936, 812146914312],[]⟩
def Q1 : Co := [-648021818039902059901549963711745700, 51789136182191100563297570258288880, 133395223797641319384735341130984, 12881777010677486315032626288, -111404920164920693851743716]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[6794699906580226416000000],[12339825640386358867494375, -221465371589316622041825, 480126818854592787750, 2679445140805331838, 715307986312771, -2240115722317],[5545125733806132451494375, -221465371589316622041825, 480126818854592787750, 2679445140805331838, 715307986312771, -2240115722317],[-3758653193902348648893750, 378987745650400164674250, -741701487107250447900, -4042021667333140140, -956153046788430, 3315524671810],[-7402884085474082655847500, 54620498452717294424700, -109276075300967563800, -658434307138761768, -237231462918556, 582353386412],[-608184178893856239847500, 54620498452717294424700, -109276075300967563800, -658434307138761768, -237231462918556, 582353386412]⟩
def Q2 : Co := [-147292965971250910964222699456565000, 181934232679264221593186421448428000, 457133287377715985915038291179600, 29441671554711340028047039200, -373751930878947479094987400]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[3758653193902348648893750, -378987745650400164674250, 741701487107250447900, 4042021667333140140, 956153046788430, -3315524671810],[9303778927708481100388125, -600453117239716786716075, 1221828305961843235650, 6721466808138471978, 1671461033101201, -5555640394127],[7700659894124256604800000],[],[-3644230891571734006953750, -324367247197682870249550, 632425411806282884100, 3383587360194378372, 718921583869874, -2733171285398],[-3644230891571734006953750, -324367247197682870249550, 632425411806282884100, 3383587360194378372, 718921583869874, -2733171285398]⟩
def Q3 : Co := [4273882656391590459317649321708266175, -113639250665322279744459532889265780, -279571453832573461975427538661958, -4462381236260773336030460596, 222796478547349623956408607]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[6794699906580226416000000],[14495359800704483020800000],[7700659894124256604800000],[-1603119033584224495588125, 600453117239716786716075, -1221828305961843235650, -6721466808138471978, -1671461033101201, 5555640394127],[-9303778927708481100388125, 600453117239716786716075, -1221828305961843235650, -6721466808138471978, -1671461033101201, 5555640394127],[-5545125733806132451494375, 221465371589316622041825, -480126818854592787750, -2679445140805331838, -715307986312771, 2240115722317]⟩
def Q4 : Co := [-2776356814025376331521828028989018675, -159262098353574052645320099283376220, -406128477234000516897129898107442, -39700126095806236706040098204, 337831417771071594686072493]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [12909929822502430190400000, 45297999377201509440000]=true := by decide +kernel
def W0 : Co := [3644230891571734006953750, 324367247197682870249550, -632425411806282884100, -3383587360194378372, -718921583869874, 2733171285398]
def W2 : Co := [3036046712677877767106250, 378987745650400164674250, -741701487107250447900, -4042021667333140140, -956153046788430, 3315524671810]
def W3 : Co := [2760732019121273923455000, -96688393627357860258600, 194882479593101178480, 1015466646129406128, 210615727026936, -812146914312]
def W4 : Co := [997921174781074725438750, -282299352023042304415650, 546819007514149269420, 3026555021203734012, 745537319761494, -2503377757498]
def W5 : Co := [1900894842234398444540625, -545832618786999492291375, 1112552230660875671850, 6063032500999710210, 1434229570182645, -4973287007715]
def W8 : Co := [3036046712677877767106250, 378987745650400164674250, -741701487107250447900, -4042021667333140140, -956153046788430, 3315524671810]
def W9 : Co := [2155534160318124153305625, 221465371589316622041825, -480126818854592787750, -2679445140805331838, -715307986312771, 2240115722317]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,W9,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,w2,0⟩ (support c)+
    dot ⟨w5,w9,0,0,0,w3+w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=12909929822502430190400000) (β:=45297999377201509440000) (by decide) affine (f2.hold z.2.2.1)
end I6

namespace I7
def B : Int := 117055200
def P : Co := [3519, -52037, 517, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[45880746, 324348, 906],[98572110, 102260, 430],[52691364, -222088, -476],[],[],[]⟩
def Q0 : Co := [-4509828816, -14662704]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[103284000],[116676039, 830802, 1359],[70795293, 506454, 453],[-45880746, -324348, -906],[-45880746, -324348, -906],[]⟩
def Q1 : Co := [-16158977496, -27908424]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[103284000],[187471332, 1337256, 1812],[84187332, 1337256, 1812],[-45880746, -324348, -906],[-116676039, -830802, -1359],[-13392039, -830802, -1359]⟩
def Q2 : Co := [-16158977496, -27908424]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[45880746, 324348, 906],[130068078, 1661604, 2718],[117055200],[],[-52691364, 222088, 476],[-52691364, 222088, 476]⟩
def Q3 : Co := [-49018528416, -41154144]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[103284000],[220339200],[117055200],[-13012878, -1661604, -2718],[-130068078, -1661604, -2718],[-84187332, -1337256, -1812]⟩
def Q4 : Co := [85846312224, 111633696]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [198993840, 688560]=true := by decide +kernel
def W0 : Co := [52691364, -222088, -476]
def W2 : Co := [57403254, -324348, -906]
def W3 : Co := [45880746, 324348, 906]
def W4 : Co := [18103929, 728542, 929]
def W5 : Co := [13392039, 830802, 1359]
def W8 : Co := [57403254, -324348, -906]
def W9 : Co := [32867868, -1337256, -1812]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W5,W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W5),W9,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w5,w2,0⟩ (support c)+
    dot ⟨w4+w5,w9,0,0,0,w3⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=198993840) (β:=688560) (by decide) affine (f1.hold z.2.1)
end I7

namespace I8
def B : Int := 10030000
def P : Co := [137443, -167449, 293, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[3526225, -30000, -25],[6845950, -30500, -50],[6845950, -30500, -50],[],[],[]⟩
def Q0 : Co := [42085625, 31875]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[8850000],[12169725, -500, -25],[3319725, -500, -25],[-3526225, 30000, 25],[-3526225, 30000, 25],[]⟩
def Q1 : Co := [-19698750, -21250]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[8850000],[12878793, 450, -7],[9320932, -950, -18],[-3557861, -1400, -11],[-6877586, -900, 14],[-3319725, 500, 25]⟩
def Q2 : Co := [681275, -4675]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[3557861, 1400, 11],[13587861, 1400, 11],[10030000],[],[-6845950, 30500, 50],[-3319725, 500, 25]⟩
def Q3 : Co := [-23749425, -1275]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[8850000],[18880000],[10030000],[-3557861, -1400, -11],[-12878793, -450, 7],[-4028793, -450, 7]⟩
def Q4 : Co := [681275, -4675]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [17287000, 59000]=true := by decide +kernel
def W0 : Co := [3319725, -500, -25]
def W2 : Co := [5292139, -1400, -11]
def W3 : Co := [3526225, -30000, -25]
def W4 : Co := [31636, 31400, 36]
def W5 : Co := [6001207, -450, 7]
def W8 : Co := [5292139, -1400, -11]
def W9 : Co := [709068, 950, 18]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W4),W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],W5,[],W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W5 W9),[],[],[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w4,w0,0,0⟩ (support b)+
    dot ⟨0,w8,0,w5,0,w2⟩ (support c)+
    dot ⟨w5+w9,0,0,0,w3,w4⟩ (support d)+
    dot ⟨0,0,0,w9,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=17287000) (β:=59000) (by decide) affine (f1.hold z.2.1)
end I8

namespace I9
def B : Int := 2058190000
def P : Co := [3228000, -13102800, -28490, 361]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[1222640800, 661280, 6137],[1222640800, 661280, 6137],[1211032400, -111860, -12274],[],[],[]⟩
def Q0 : Co := [-2078175880, -14188744]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1816050000],[3104678800, -11968820, 15162],[1288628800, -11968820, 15162],[-1234249200, -1434420, -24548],[-1234249200, -1434420, -24548],[]⟩
def Q1 : Co := [22857067120, -35054544]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1234249200, 1434420, 24548],[2445281600, 1322560, 12274],[1211032400, -111860, -12274],[-11608400, -773140, -18411],[-1222640800, -661280, -6137],[]⟩
def Q2 : Co := [-2078175880, -14188744]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1234249200, 1434420, 24548],[2522878000, -10534400, 39710],[2058190000],[],[-1211032400, 111860, 12274],[-1211032400, 111860, 12274]⟩
def Q3 : Co := [20393468600, 17551820]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1816050000],[3874240000],[2058190000],[-464688000, 10534400, -39710],[-2522878000, 10534400, -39710],[-1288628800, 11968820, -15162]⟩
def Q4 : Co := [-39094183960, 45880212]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [3656314000, 1210700]=true := by decide +kernel
def W1 : Co := [1211032400, -111860, -12274]
def W2 : Co := [1211032400, -111860, -12274]
def W3 : Co := [11608400, 773140, 18411]
def W4 : Co := [77596400, -11856960, 27436]
def W5 : Co := [1222640800, 661280, 6137]
def W7 : Co := [581800800, -1434420, -24548]
def W9 : Co := [769561200, 11968820, -15162]
def L0 : Six Co := ⟨[],W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W2 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],W5,[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W7⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 1 d e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w2+w4,0,0⟩ (support b)+
    dot ⟨w2,0,w5,0,w1,0⟩ (support c)+
    dot ⟨w4,w9,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,0,0,w9,w7⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=3656314000) (β:=1210700) (by decide) affine (f2.hold z.2.2.1)
end I9

namespace I18
def B : Int := 587201760000
def P : Co := [119827146241, -125911556324, 40393926, 16156, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[172657140998, 69488406, 42594, 2],[521326733097, 276939009, 63891, 3],[352321056000],[],[],[]⟩
def Q0 : Co := [-6815931737, -449446, -17]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[518119200000],[521326733097, 276939009, 63891, 3],[348669592099, 207450603, 21297, 1],[-172657140998, -69488406, -42594, -2],[-172657140998, -69488406, -42594, -2],[]⟩
def Q1 : Co := [-19295348296, -3595568, -136]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[518119200000],[870440256000],[352321056000],[-169005677097, -276939009, -63891, -3],[-521326733097, -276939009, -63891, -3],[-3207533097, -276939009, -63891, -3]⟩
def Q2 : Co := [26111280033, 4045014, 153]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[259059600000],[846261360000],[587201760000],[],[-352321056000],[-352321056000]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[518119200000],[1105320960000],[587201760000],[-259059600000],[-611380656000],[-352321056000]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [1042801243200, 345412800]=true := by decide +kernel
def W0 : Co := [348669592099, 207450603, 21297, 1]
def W1 : Co := [3651463901, -207450603, -21297, -1]
def W2 : Co := [345462059002, -69488406, -42594, -2]
def W3 : Co := [169005677097, 276939009, 63891, 3]
def W5 : Co := [90053922903, -276939009, -63891, -3]
def W8 : Co := [259059600000]
def W9 : Co := [234880704000]
def L0 : Six Co := ⟨W0,W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),[],(plus W1 W2),[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],[],(plus W3 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,[],W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,0,w1+w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,0,w3+w5⟩ (support d)+
    dot ⟨0,0,0,w9,0,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 1 b c) (h3 : R 2 a d) (h5 : R 2 c d) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h1 h2 h3 h5 h8 h9
      (val t W0) (val t W1) (val t W2) (val t W3) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=1042801243200) (β:=345412800) (by decide) affine (f1.hold z.2.1)
end I18

end Quint05
