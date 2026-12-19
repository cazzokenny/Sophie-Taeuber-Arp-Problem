import Plus.FivePrice
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e : Box}
open Mixed
namespace C66
def B : Int := 41248350000000000
def P : Co := [3304882567450624, -4041142098248704, 318252510144, -7181104, 49]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[-19404894222443008, -1606223836224, 91559076, -833],[6442827855481856, -5291090284032, 301606368, -2744],[41248350000000000],[41248350000000000],[41248350000000000],[21843455777556992, -1606223836224, 91559076, -833]⟩
def Q0 : Co := [391216456252160, 22117800320, -301840]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[41248350000000000],[6442827855481856, -5291090284032, 301606368, -2744],[-19346982117924864, 7809701447808, -210047292, 1911],[19404894222443008, 1606223836224, -91559076, 833],[41248350000000000],[41248350000000000]⟩
def Q1 : Co := [-680815250858560, 143406646880, -1957060]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[41248350000000000],[41248350000000000],[11922794463870464, -1322772571008, 75401592, -686],[5479966608388608, 3968317713024, -226204776, 2058],[-6442827855481856, 5291090284032, -301606368, 2744],[34805522144518144, 5291090284032, -301606368, 2744]⟩
def Q2 : Co := [-497911853411840, -28149927680, 384160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[25789809973406720, -13100791731840, 511653660, -4655],[6442827855481856, -5291090284032, 301606368, -2744],[25847722077924864, -3684866447808, 210047292, -1911],[19404894222443008, 1606223836224, -91559076, 833],[38751876340367872, -6203477611584, 118488216, -1078],[19346982117924864, -7809701447808, 210047292, -1911]⟩
def Q3 : Co := [1285422501430080, -109224591840, 1490580]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[29325555536129536, 1322772571008, -75401592, 686],[41248350000000000],[41248350000000000],[34805522144518144, 5291090284032, -301606368, 2744],[-6442827855481856, 5291090284032, -301606368, 2744],[-11922794463870464, 1322772571008, -75401592, 686]⟩
def Q4 : Co := [-497911853411840, -28149927680, 384160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [130245789960000000,4124835000000]=true := by decide +kernel
def W0 : Co := [2496473659632128, 6203477611584, -118488216, 1078]
def W1 : Co := []
def W2 : Co := [15458540026593280, 13100791731840, -511653660, 4655]
def W3 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W4 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W5 : Co := [31269776581795328, -9132474018816, 285448884, -2597]
def W6 : Co := [15400627922075136, 3684866447808, -210047292, 1911]
def W7 : Co := []
def W8 : Co := [34805522144518144, 5291090284032, -301606368, 2744]
def W9 : Co := [13924927614054400, -2362093876800, 134645700, -1225]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,(plus W4 W7),W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W1,(plus W2 W5),[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],(plus W5 W9),[],W3,[],W4⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W6 W9),(plus W7 W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4+w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w1,w2+w5,0⟩ (support c)+
    dot ⟨0,w5+w9,0,w3,0,w4⟩ (support d)+
    dot ⟨0,0,0,0,w6+w9,w7+w8⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=4124835000000) (α:=130245789960000000) (by decide) affine f1 z.2.1
end C66
namespace C67
def B : Int := 41248350000000000
def P : Co := [3304882567450624, -4041142098248704, 318252510144, -7181104, 49]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[-19404894222443008, -1606223836224, 91559076, -833],[6442827855481856, -5291090284032, 301606368, -2744],[41248350000000000],[41248350000000000],[41248350000000000],[21843455777556992, -1606223836224, 91559076, -833]⟩
def Q0 : Co := [391216456252160, 22117800320, -301840]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[41248350000000000],[6442827855481856, -5291090284032, 301606368, -2744],[-19346982117924864, 7809701447808, -210047292, 1911],[19404894222443008, 1606223836224, -91559076, 833],[41248350000000000],[41248350000000000]⟩
def Q1 : Co := [-680815250858560, 143406646880, -1957060]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[41248350000000000],[41248350000000000],[29325555536129536, 1322772571008, -75401592, 686],[-11922794463870464, 1322772571008, -75401592, 686],[-6442827855481856, 5291090284032, -301606368, 2744],[34805522144518144, 5291090284032, -301606368, 2744]⟩
def Q2 : Co := [-497911853411840, -28149927680, 384160]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[25789809973406720, -13100791731840, 511653660, -4655],[6442827855481856, -5291090284032, 301606368, -2744],[25847722077924864, -3684866447808, 210047292, -1911],[19404894222443008, 1606223836224, -91559076, 833],[38751876340367872, -6203477611584, 118488216, -1078],[19346982117924864, -7809701447808, 210047292, -1911]⟩
def Q3 : Co := [1285422501430080, -109224591840, 1490580]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[11922794463870464, -1322772571008, 75401592, -686],[41248350000000000],[41248350000000000],[34805522144518144, 5291090284032, -301606368, 2744],[-6442827855481856, 5291090284032, -301606368, 2744],[5479966608388608, 3968317713024, -226204776, 2058]⟩
def Q4 : Co := [-497911853411840, -28149927680, 384160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [130245789960000000,4124835000000]=true := by decide +kernel
def W0 : Co := [2496473659632128, 6203477611584, -118488216, 1078]
def W1 : Co := []
def W2 : Co := [15458540026593280, 13100791731840, -511653660, 4655]
def W3 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W4 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W5 : Co := [13867015509536256, -11778019160832, 436252068, -3969]
def W6 : Co := [15400627922075136, 3684866447808, -210047292, 1911]
def W7 : Co := []
def W8 : Co := [34805522144518144, 5291090284032, -301606368, 2744]
def W9 : Co := [31327688686313472, 283451265216, -16157484, 147]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,(plus W4 W7),W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],(plus W1 W8),(plus W2 W5),[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],(plus W5 W9),[],W3,[],W4⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W8,[],[],[],(plus W6 W9),W7⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4+w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w1+w8,w2+w5,0⟩ (support c)+
    dot ⟨0,w5+w9,0,w3,0,w4⟩ (support d)+
    dot ⟨w8,0,0,0,w6+w9,w7⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=4124835000000) (α:=130245789960000000) (by decide) affine f1 z.2.1
end C67
namespace C68
def B : Int := 41248350000000000
def P : Co := [3304882567450624, -4041142098248704, 318252510144, -7181104, 49]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[-6442827855481856, 5291090284032, -301606368, 2744],[-11922794463870464, 1322772571008, -75401592, 686],[29325555536129536, 1322772571008, -75401592, 686],[41248350000000000],[41248350000000000],[34805522144518144, 5291090284032, -301606368, 2744]⟩
def Q0 : Co := [-497911853411840, -28149927680, 384160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[41248350000000000],[19404894222443008, 1606223836224, -91559076, 833],[-19346982117924864, 7809701447808, -210047292, 1911],[6442827855481856, -5291090284032, 301606368, -2744],[41248350000000000],[41248350000000000]⟩
def Q1 : Co := [-680815250858560, 143406646880, -1957060]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[41248350000000000],[41248350000000000],[41248350000000000],[6442827855481856, -5291090284032, 301606368, -2744],[-19404894222443008, -1606223836224, 91559076, -833],[21843455777556992, -1606223836224, 91559076, -833]⟩
def Q2 : Co := [391216456252160, 22117800320, -301840]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[38751876340367872, -6203477611584, 118488216, -1078],[19404894222443008, 1606223836224, -91559076, 833],[25847722077924864, -3684866447808, 210047292, -1911],[6442827855481856, -5291090284032, 301606368, -2744],[25789809973406720, -13100791731840, 511653660, -4655],[19346982117924864, -7809701447808, 210047292, -1911]⟩
def Q3 : Co := [1285422501430080, -109224591840, 1490580]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-6442827855481856, 5291090284032, -301606368, 2744],[34805522144518144, 5291090284032, -301606368, 2744],[41248350000000000],[41248350000000000],[11922794463870464, -1322772571008, 75401592, -686],[5479966608388608, 3968317713024, -226204776, 2058]⟩
def Q4 : Co := [-497911853411840, -28149927680, 384160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [130245789960000000,4124835000000]=true := by decide +kernel
def W0 : Co := [15458540026593280, 13100791731840, -511653660, 4655]
def W1 : Co := []
def W2 : Co := [2496473659632128, 6203477611584, -118488216, 1078]
def W3 : Co := [13867015509536256, -11778019160832, 436252068, -3969]
def W4 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W5 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W6 : Co := [34805522144518144, 5291090284032, -301606368, 2744]
def W7 : Co := []
def W8 : Co := [15400627922075136, 3684866447808, -210047292, 1911]
def W9 : Co := [31327688686313472, 283451265216, -16157484, 147]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,(plus W4 W7),W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],(plus W1 W8),(plus W2 W5),[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],(plus W3 W9),[],W4⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],W6,W7⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4+w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w1+w8,w2+w5,0⟩ (support c)+
    dot ⟨0,w5,0,w3+w9,0,w4⟩ (support d)+
    dot ⟨w8+w9,0,0,0,w6,w7⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=4124835000000) (α:=130245789960000000) (by decide) affine f1 z.2.1
end C68
namespace C69
def B : Int := 41248350000000000
def P : Co := [3304882567450624, -4041142098248704, 318252510144, -7181104, 49]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 23 := by decide +kernel
def H0 : Six Co := ⟨[-6442827855481856, 5291090284032, -301606368, 2744],[5479966608388608, 3968317713024, -226204776, 2058],[11922794463870464, -1322772571008, 75401592, -686],[41248350000000000],[41248350000000000],[34805522144518144, 5291090284032, -301606368, 2744]⟩
def Q0 : Co := [-497911853411840, -28149927680, 384160]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[41248350000000000],[19404894222443008, 1606223836224, -91559076, 833],[-19346982117924864, 7809701447808, -210047292, 1911],[6442827855481856, -5291090284032, 301606368, -2744],[41248350000000000],[41248350000000000]⟩
def Q1 : Co := [-680815250858560, 143406646880, -1957060]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[41248350000000000],[41248350000000000],[41248350000000000],[6442827855481856, -5291090284032, 301606368, -2744],[-19404894222443008, -1606223836224, 91559076, -833],[21843455777556992, -1606223836224, 91559076, -833]⟩
def Q2 : Co := [391216456252160, 22117800320, -301840]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[38751876340367872, -6203477611584, 118488216, -1078],[19404894222443008, 1606223836224, -91559076, 833],[25847722077924864, -3684866447808, 210047292, -1911],[6442827855481856, -5291090284032, 301606368, -2744],[25789809973406720, -13100791731840, 511653660, -4655],[19346982117924864, -7809701447808, 210047292, -1911]⟩
def Q3 : Co := [1285422501430080, -109224591840, 1490580]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-6442827855481856, 5291090284032, -301606368, 2744],[34805522144518144, 5291090284032, -301606368, 2744],[41248350000000000],[41248350000000000],[29325555536129536, 1322772571008, -75401592, 686],[-11922794463870464, 1322772571008, -75401592, 686]⟩
def Q4 : Co := [-497911853411840, -28149927680, 384160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [130245789960000000,4124835000000]=true := by decide +kernel
def W0 : Co := [15458540026593280, 13100791731840, -511653660, 4655]
def W1 : Co := []
def W2 : Co := [2496473659632128, 6203477611584, -118488216, 1078]
def W3 : Co := [31269776581795328, -9132474018816, 285448884, -2597]
def W4 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W5 : Co := [45194704195849728, -11494567895616, 420094584, -3822]
def W6 : Co := [34805522144518144, 5291090284032, -301606368, 2744]
def W7 : Co := []
def W8 : Co := [15400627922075136, 3684866447808, -210047292, 1911]
def W9 : Co := [13924927614054400, -2362093876800, 134645700, -1225]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),[],W6,[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,(plus W4 W7),W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],(plus W1 W8),(plus W2 W5),[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],(plus W3 W9),[],W4⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],[],(plus W6 W7)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,0,w6,0,0,0⟩ (support a)+
    dot ⟨0,w2,w4+w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,0,w1+w8,w2+w5,0⟩ (support c)+
    dot ⟨0,w5,0,w3+w9,0,w4⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 2 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=4124835000000) (α:=130245789960000000) (by decide) affine f1 z.2.1
end C69
namespace C70
def B : Int := 10000
def P : Co := [516, -15492, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[-2254, -1],[-2254, -1],[7746, -1],[10000],[10000],[7746, -1]⟩
def Q0 : Co := [10]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[9000],[-1000],[],[2254, 1],[10000],[10000]⟩
def Q1 : Co := [-5]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10000],[10000],[],[1000],[1000],[10000]⟩
def Q2 : Co := [0]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[10000],[10000],[10000],[1000],[1000],[]⟩
def Q3 : Co := [0]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-1000],[9000],[10000],[10000],[2254, 1],[]⟩
def Q4 : Co := [-5]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [30254,1]=true := by decide +kernel
def W0 : Co := [7746, -1]
def W1 : Co := []
def W2 : Co := [10000]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [11000]
def W6 : Co := [7746, -1]
def W7 : Co := [1254, 1]
def W8 : Co := []
def W9 : Co := [10000]
def L0 : Six Co := ⟨(plus W0 W1),(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W1,W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],W9,(plus W3 W4),W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],W6,(plus W7 W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w1,w2,0⟩ (support c)+
    dot ⟨0,0,0,w9,w3+w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=1) (α:=30254) (by decide) affine f1 z.2.1
end C70
end Five
