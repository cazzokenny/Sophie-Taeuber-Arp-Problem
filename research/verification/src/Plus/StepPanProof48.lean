import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I195
def B : Int := 5196000
def P : Co := [1108944, -1679664, -11276, 816, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[2936016, 123768, -2052, -54],[6103920, -618840, 10260, 270],[3167904, -742608, 12312, 324],[],[],[]⟩
def Q0 : Co := [21669120, 570240, -38880]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[8868576, 503248, -5472, -144],[10392000],[3167904, -742608, 12312, 324],[-2936016, -123768, 2052, 54],[-4459440, 379480, -3420, -90],[-1523424, 503248, -5472, -144]⟩
def Q1 : Co := [5488000, 1056000, -72000]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[7224096, 742608, -12312, -324],[10392000],[5196000],[-2090976, 185652, -3078, -81],[-7286976, 185652, -3078, -81],[-3167904, 742608, -12312, -324]⟩
def Q2 : Co := [-32503680, -855360, 58320]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[4119072, 556956, -9234, -243],[7286976, -185652, 3078, 81],[5196000],[],[-3167904, 742608, -12312, -324],[-3167904, 742608, -12312, -324]⟩
def Q3 : Co := [-32503680, -855360, 58320]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[10392000],[10392000],[1523424, -503248, 5472, 144],[-2936016, -123768, 2052, 54],[-2936016, -123768, 2052, 54],[]⟩
def Q4 : Co := [37850240, 84480, -5760]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [13509600, 519600]=true := by decide +kernel
def W0 : Co := [1644480, -239360, 6840, 180]
def W2 : Co := [3105024, 185652, -3078, -81]
def W3 : Co := [2936016, 123768, -2052, -54]
def W4 : Co := [1183056, 433188, -7182, -189]
def W5 : Co := [2028096, 742608, -12312, -324]
def W6 : Co := [1523424, -503248, 5472, 144]
def W7 : Co := [5932560, 379480, -3420, -90]
def L0 : Six Co := ⟨(plus W0 W6),[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],(plus W2 W4),W0,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],(plus W3 W4)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) :
    dot ⟨w0+w6,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2+w4,w0,0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3+w4⟩ (support d)+
    dot ⟨0,0,w7,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h7
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W7)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=13509600) (β:=519600) (by decide) affine (f1.hold z.2.1)
end I195

namespace I196
def B : Int := 355196810946927268740000000000000000000
def P : Co := [-1009550846908632768984639, 1249483789241146180944696, 8356615854961260187612, -26137987059086982392, -3001824901726330, 2328263775112, 562210652, 42424, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[272003891076069978461431510452837913935, 3902306405112518477606027228075536015, -8938159606523889089697067571410485, -1148106661935319578704555948325, 781989763901437382680119725, 193431959465034749394445, 14715780387902746105, 348243035010505],[272003891076069978461431510452837913935, 3902306405112518477606027228075536015, -8938159606523889089697067571410485, -1148106661935319578704555948325, 781989763901437382680119725, 193431959465034749394445, 14715780387902746105, 348243035010505],[272003891076069978461431510452837913935, 3902306405112518477606027228075536015, -8938159606523889089697067571410485, -1148106661935319578704555948325, 781989763901437382680119725, 193431959465034749394445, 14715780387902746105, 348243035010505],[],[],[]⟩
def Q0 : Co := [16965445067402157671143229219723478051477522874482250, -30510536787396387195110073101177209433161108985500, -4341369566963831443095654487826156971784946250, 2624192824303562528090251389737897092635000, 665449475279539312706998459633821033750, 51044413278151386619456039440854500, 1212732114333278111654603550250]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[622670272725960060080574357123150829848, 453110586028958135161053069495617112, -1984478449841518752189223915982088, -206277265595692794210797145160, 177410511075571955479070280, 42142847429154555464456, 3163989788246274984, 74411549750504],[710393621893854537480000000000000000000],[355196810946927268740000000000000000000],[-347397875810089705796751535684726244772, -502067473569973568371579604243425668, 2976717674762278128283835873973132, 309415898393539191316195717740, -266115766613357933218605420, -63214271143731833196684, -4745984682369412476, -111617324625756],[-435121224977984183196177178561575414924, -48956887541015433210526534747808556, 992239224920759376094611957991044, 103138632797846397105398572580, -88705255537785977739535140, -21071423714577277732228, -1581994894123137492, -37205774875252],[-87723349167894477399425642876849170152, 453110586028958135161053069495617112, -1984478449841518752189223915982088, -206277265595692794210797145160, 177410511075571955479070280, 42142847429154555464456, 3163989788246274984, 74411549750504]⟩
def Q1 : Co := [-150605692284980220458701266767298830608725510401280, 3009646613777528277484554776808935531379586813440, 280934062868956822779676581898290763044691200, -270264724462199957425669078594692481612800, -63177514246223532637478543782532883200, -4719394775375133196638952496181760, -110741574725434638092965080320]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[205862209783735747183215892807877074620, 777579654125468069162632673739042780, -4961196124603796880473059789955220, -515693163989231985526992862900, 443526277688929888697675700, 105357118572886388661140, 7909974470615687460, 186028874376260],[561059020730663015923215892807877074620, 777579654125468069162632673739042780, -4961196124603796880473059789955220, -515693163989231985526992862900, 443526277688929888697675700, 105357118572886388661140, 7909974470615687460, 186028874376260],[355196810946927268740000000000000000000],[],[-272003891076069978461431510452837913935, -3902306405112518477606027228075536015, 8938159606523889089697067571410485, 1148106661935319578704555948325, -781989763901437382680119725, -193431959465034749394445, -14715780387902746105, -348243035010505],[-66141681292334231278215617644960839315, -3124726750987050408443394554336493235, 3976963481920092209224007781455265, 632413497946087593177563085425, -338463486212507493982444025, -88074840892148360733305, -6805805917287058645, -162214160634245]⟩
def Q2 : Co := [-9241152753535637877772251188411499489287926911150000, 24575366387512471209292523449478614342793981700000, 3106756676972706718919322440563043601254750000, -2136469907257964709068135453528106389000000, -527588965050446371506792305300767250000, -40127662593999490087088814538300000, -949597775230551709447936350000]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[347397875810089705796751535684726244772, 502067473569973568371579604243425668, -2976717674762278128283835873973132, -309415898393539191316195717740, 266115766613357933218605420, 63214271143731833196684, 4745984682369412476, 111617324625756],[702594686757016974536751535684726244772, 502067473569973568371579604243425668, -2976717674762278128283835873973132, -309415898393539191316195717740, 266115766613357933218605420, 63214271143731833196684, 4745984682369412476, 111617324625756],[355196810946927268740000000000000000000],[-205862209783735747183215892807877074620, -777579654125468069162632673739042780, 4961196124603796880473059789955220, 515693163989231985526992862900, -443526277688929888697675700, -105357118572886388661140, -7909974470615687460, -186028874376260],[-293585558951630224582641535684726244772, -324469068096509934001579604243425668, 2976717674762278128283835873973132, 309415898393539191316195717740, -266115766613357933218605420, -63214271143731833196684, -4745984682369412476, -111617324625756],[-87723349167894477399425642876849170152, 453110586028958135161053069495617112, -1984478449841518752189223915982088, -206277265595692794210797145160, 177410511075571955479070280, 42142847429154555464456, 3163989788246274984, 74411549750504]⟩
def Q3 : Co := [-150605692284980220458701266767298830608725510401280, 3009646613777528277484554776808935531379586813440, 280934062868956822779676581898290763044691200, -270264724462199957425669078594692481612800, -63177514246223532637478543782532883200, -4719394775375133196638952496181760, -110741574725434638092965080320]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[710393621893854537480000000000000000000],[710393621893854537480000000000000000000],[87723349167894477399425642876849170152, -453110586028958135161053069495617112, 1984478449841518752189223915982088, 206277265595692794210797145160, -177410511075571955479070280, -42142847429154555464456, -3163989788246274984, -74411549750504],[-205862209783735747183215892807877074620, -777579654125468069162632673739042780, 4961196124603796880473059789955220, 515693163989231985526992862900, -443526277688929888697675700, -105357118572886388661140, -7909974470615687460, -186028874376260],[-272003891076069978461431510452837913935, -3902306405112518477606027228075536015, 8938159606523889089697067571410485, 1148106661935319578704555948325, -781989763901437382680119725, -193431959465034749394445, -14715780387902746105, -348243035010505],[]⟩
def Q4 : Co := [-7423080929296559352453575497777380900972144942529690, -84122827671140569151559901919275972392046341380, 672744764253211078616978883466531844440813850, 52806531878802095829222220979594259590600, -11505481736645875925249066767988017350, -1477961133401630139089319910190980, -41651189651857126020737039610]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [818018255610773499908220000000000000000, 355196810946927268740000000000000000]=true := by decide +kernel
def W1 : Co := [205862209783735747183215892807877074620, 777579654125468069162632673739042780, -4961196124603796880473059789955220, -515693163989231985526992862900, 443526277688929888697675700, 105357118572886388661140, 7909974470615687460, 186028874376260]
def W4 : Co := [267473461779032791340574357123150829848, 453110586028958135161053069495617112, -1984478449841518752189223915982088, -206277265595692794210797145160, 177410511075571955479070280, 42142847429154555464456, 3163989788246274984, 74411549750504]
def W5 : Co := [267473461779032791340574357123150829848, 453110586028958135161053069495617112, -1984478449841518752189223915982088, -206277265595692794210797145160, 177410511075571955479070280, 42142847429154555464456, 3163989788246274984, 74411549750504]
def W6 : Co := [66141681292334231278215617644960839315, 3124726750987050408443394554336493235, -3976963481920092209224007781455265, -632413497946087593177563085425, 338463486212507493982444025, 88074840892148360733305, 6805805917287058645, 162214160634245]
def W7 : Co := [275272396915870354283822821438424585076, -48956887541015433210526534747808556, 992239224920759376094611957991044, 103138632797846397105398572580, -88705255537785977739535140, -21071423714577277732228, -1581994894123137492, -37205774875252]
def W8 : Co := [21581667875560246121210025231888330837, -3577837337016008543604447623832110347, 5961441931761610961413231697437353, 838690763541780387388360230585, -515873997288079449461514305, -130217688321302916197761, -9969795705533333629, -236625710384749]
def W9 : Co := [141535666026353958613535642876849170152, -275512180555494500791053069495617112, 1984478449841518752189223915982088, 206277265595692794210797145160, -177410511075571955479070280, -42142847429154555464456, -3163989788246274984, -74411549750504]
def L0 : Six Co := ⟨[],(plus W1 W6),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W5 W8),[],[],[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],W5,[],W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W9),W8,W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 0 c e) (h9 : R 5 d e)
    (w1 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w1+w6,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w4,0,w7⟩ (support b)+
    dot ⟨w5+w8,0,0,0,w1,0⟩ (support c)+
    dot ⟨w4,0,0,w5,0,w9⟩ (support d)+
    dot ⟨0,0,w7+w9,w8,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h4 h5 h6 h7 h8 h9
      (val t W1) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=818018255610773499908220000000000000000) (β:=355196810946927268740000000000000000) (by decide) affine (f1.hold z.2.1)
end I196

namespace I197
def B : Int := 2076800
def P : Co := [544628, -809596, 3893]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[1619192, -15572],[1619192, -15572],[1619192, -15572],[],[],[]⟩
def Q0 : Co := [622880]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3644236, 1374],[4153600],[2076800],[-2035086, -1299],[-2544450, 75],[-509364, 1374]⟩
def Q1 : Co := [-4320]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1209654, 1911],[3286454, 1911],[2076800],[],[-1619192, 15572],[-509364, 1374]⟩
def Q2 : Co := [-504320]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2035086, 1299],[4111886, 1299],[2076800],[-1209654, -1911],[-1719018, -537],[-509364, 1374]⟩
def Q3 : Co := [-4320]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4153600],[4153600],[509364, -1374],[-1109828, 14198],[-1619192, 15572],[]⟩
def Q4 : Co := [-109920]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [4444352, 20768]=true := by decide +kernel
def W1 : Co := [1109828, -14198]
def W4 : Co := [1567436, 1374]
def W5 : Co := [1567436, 1374]
def W6 : Co := [509364, -1374]
def W7 : Co := [1609150, 75]
def W8 : Co := [99826, 16109]
def W9 : Co := [825432, -612]
def L0 : Six Co := ⟨[],(plus W1 W6),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,[],[],[],W1,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],W5,[],W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w1 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w1+w6,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w4,0,w7⟩ (support b)+
    dot ⟨w5,0,0,0,w1,w8⟩ (support c)+
    dot ⟨w4,0,0,w5,0,w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 0 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h4 h5 h6 h7 h8 h9
      (val t W1) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=4444352) (β:=20768) (by decide) affine (f2.hold z.2.2.1)
end I197

namespace I198
def B : Int := 152400
def P : Co := [29700, -62820, 3893]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[125640, -15572],[125640, -15572],[125640, -15572],[],[],[]⟩
def Q0 : Co := [622880]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[266820, 1374],[304800],[152400],[-148770, -1299],[-186750, 75],[-37980, 1374]⟩
def Q1 : Co := [-4320]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[145140, 2598],[183120, 1224],[152400],[],[-125640, 15572],[-37980, 1374]⟩
def Q2 : Co := [-504320]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[148770, 1299],[301170, 1299],[152400],[-30720, -1224],[-183120, -1224],[-37980, 1374]⟩
def Q3 : Co := [-4320]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[304800],[304800],[37980, -1374],[-87660, 14198],[-125640, 15572],[]⟩
def Q4 : Co := [-109920]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [350520, 1524]=true := by decide +kernel
def W1 : Co := [87660, -14198]
def W4 : Co := [114420, 1374]
def W5 : Co := [114420, 1374]
def W6 : Co := [37980, -1374]
def W7 : Co := [118050, 75]
def W8 : Co := [57480, 16796]
def W9 : Co := [3630, -1299]
def L0 : Six Co := ⟨[],(plus W1 W6),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W5,[],[],W1,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],[],[],W5,W9⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus (plus W7 W8) W9),[],W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e)
    (w1 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w1+w6,0,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w4,0,w7⟩ (support b)+
    dot ⟨0,w5,0,0,w1,w8⟩ (support c)+
    dot ⟨w4,0,0,0,w5,w9⟩ (support d)+
    dot ⟨0,0,w7+w8+w9,0,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h4 : R 3 b d) (h5 : R 1 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 5 d e) : False := by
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
    exact pay h1 h4 h5 h6 h7 h8 h9
      (val t W1) (val t W4) (val t W5) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=350520) (β:=1524) (by decide) affine (f1.hold z.2.1)
end I198

end Pan04
