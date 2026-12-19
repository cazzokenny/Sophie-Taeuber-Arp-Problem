import Plus.FivePrice
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e : Box}
open Mixed
namespace C51
def B : Int := 51547792332142080000000000000000000000000
def P : Co := [219783648083452126240051256426496, -686916021682263210286178413707264, 123181847932388247493425610752, -6721644402659667566190592, 116229096922765739520, 520681063608832, -23590485568, 14304, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-25727646302396868191472718246844967518208, -19828864490761643128847880496318144512, 2757033348040006295503124095715328, -81593958572410057848739274240, 49593919572077914267520, 16246066750255360224, -29638039985384, -724731274],[17472195785691936047736359123422483759104, 12491821861987925564423940248159072256, -1378516674020003147751562047857664, 40796979286205028924369637120, -24796959786038957133760, -8123033375127680112, 14819019992692, 362365637],[51547792332142080000000000000000000000000],[51547792332142080000000000000000000000000],[51547792332142080000000000000000000000000],[17472195785691936047736359123422483759104, 12491821861987925564423940248159072256, -1378516674020003147751562047857664, 40796979286205028924369637120, -24796959786038957133760, -8123033375127680112, 14819019992692, 362365637]⟩
def Q0 : Co := [14481794281402606431265253552871800999304929280, 12842120331148575459663723952039873309839360, -872477447571679373752586336233045363200, 5563051983792177301083744632204800, 188757041086037564798423567200, -620309576498799928288240, -9191619841489103830]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[12706289333148756735299420992297979412480, 46545894021443361407092259933717790720, -3734666343432754906612430828359680, 76604167791964578951684454400, 249933799175590485548800, -14734337626386973440, 11283617113040, 618296440],[17472195785691936047736359123422483759104, 12491821861987925564423940248159072256, -1378516674020003147751562047857664, 40796979286205028924369637120, -24796959786038957133760, -8123033375127680112, 14819019992692, 362365637],[43199842088088804239209077370267451277312, 32320686352749568693271820744477216768, -4135550022060009443254686143572992, 122390937858615086773108911360, -74390879358116871401280, -24369100125383040336, 44457059978076, 1087096911],[25727646302396868191472718246844967518208, 19828864490761643128847880496318144512, -2757033348040006295503124095715328, 81593958572410057848739274240, -49593919572077914267520, -16246066750255360224, 29638039985384, 724731274],[43199842088088804239209077370267451277312, 32320686352749568693271820744477216768, -4135550022060009443254686143572992, 122390937858615086773108911360, -74390879358116871401280, -24369100125383040336, 44457059978076, 1087096911],[17472195785691936047736359123422483759104, 12491821861987925564423940248159072256, -1378516674020003147751562047857664, 40796979286205028924369637120, -24796959786038957133760, -8123033375127680112, 14819019992692, 362365637]⟩
def Q1 : Co := [-46565897866770617670032747839780083201874083840, -14396368795553701634922481668660136727470080, 1021840861355435390620007493746914329600, -6157388508631714149993438239974400, -216866113076306894138176241600, 690199936069018619282720, 10448066520830223740]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[51547792332142080000000000000000000000000],[51547792332142080000000000000000000000000],[4765906452543179312436938131124504346624, -34054072159455435842668319685558718464, 2356149669412751758860868780502016, -35807188505759550027314817280, -274730758961629442682560, 6611304251259293328, 3535402879652, -255930803],[-12706289333148756735299420992297979412480, -46545894021443361407092259933717790720, 3734666343432754906612430828359680, -76604167791964578951684454400, -249933799175590485548800, 14734337626386973440, -11283617113040, -618296440],[4765906452543179312436938131124504346624, -34054072159455435842668319685558718464, 2356149669412751758860868780502016, -35807188505759550027314817280, -274730758961629442682560, 6611304251259293328, 3535402879652, -255930803],[51547792332142080000000000000000000000000]⟩
def Q2 : Co := [48852200476040199027036056439034491386675159040, -8284384053102901151154633398350063766507520, 125948323378484260319482420908361382400, 1340749957230856500821647376806400, -19014746332285383620708610400, -46190866553882246994320, 598363889799210310]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[46781885879598900687563061868875495653376, 34054072159455435842668319685558718464, -2356149669412751758860868780502016, 35807188505759550027314817280, 274730758961629442682560, -6611304251259293328, -3535402879652, 255930803],[51547792332142080000000000000000000000000],[51547792332142080000000000000000000000000],[34075596546450143952263640876577516240896, -12491821861987925564423940248159072256, 1378516674020003147751562047857664, -40796979286205028924369637120, 24796959786038957133760, 8123033375127680112, -14819019992692, -362365637],[-17472195785691936047736359123422483759104, -12491821861987925564423940248159072256, 1378516674020003147751562047857664, -40796979286205028924369637120, 24796959786038957133760, 8123033375127680112, -14819019992692, -362365637],[-4765906452543179312436938131124504346624, 34054072159455435842668319685558718464, -2356149669412751758860868780502016, 35807188505759550027314817280, 274730758961629442682560, -6611304251259293328, -3535402879652, 255930803]⟩
def Q3 : Co := [-8384048445336093894134281076063104592053002240, 4919316258754013663206695557485163592069120, -137655868581120138593451789211115174400, -373206716195659825955976884518400, 23561909161277356480230642400, -11849746508168222000080, -927405284570165110]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[46781885879598900687563061868875495653376, 34054072159455435842668319685558718464, -2356149669412751758860868780502016, 35807188505759550027314817280, 274730758961629442682560, -6611304251259293328, -3535402879652, 255930803],[-4765906452543179312436938131124504346624, 34054072159455435842668319685558718464, -2356149669412751758860868780502016, 35807188505759550027314817280, 274730758961629442682560, -6611304251259293328, -3535402879652, 255930803],[-17472195785691936047736359123422483759104, -12491821861987925564423940248159072256, 1378516674020003147751562047857664, -40796979286205028924369637120, 24796959786038957133760, 8123033375127680112, -14819019992692, -362365637],[34075596546450143952263640876577516240896, -12491821861987925564423940248159072256, 1378516674020003147751562047857664, -40796979286205028924369637120, 24796959786038957133760, 8123033375127680112, -14819019992692, -362365637],[51547792332142080000000000000000000000000],[51547792332142080000000000000000000000000]⟩
def Q4 : Co := [-8384048445336093894134281076063104592053002240, 4919316258754013663206695557485163592069120, -137655868581120138593451789211115174400, -373206716195659825955976884518400, 23561909161277356480230642400, -11849746508168222000080, -927405284570165110]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H0) [163860122265413243904000000000000000000000,5154779233214208000000000000000000000]=true := by decide +kernel
def W0 : Co := [60672037873780740286945436493689935036416, 44812508214737494257695760992636289024, -5514066696080012591006248191430656, 163187917144820115697478548480, -99187839144155828535040, -32492133500510720448, 59276079970768, 1449462548]
def W1 : Co := []
def W2 : Co := [22238102238235115360173297254546988105728, -21562250297467510278244379437399646208, 977632995392748611109306732644352, 4989790780445478897054819840, -299527718747668399816320, -1511729123868386784, 18354422872344, 106434834]
def W3 : Co := [8347950244053275760790922629732548722688, -32320686352749568693271820744477216768, 4135550022060009443254686143572992, -122390937858615086773108911360, 74390879358116871401280, 24369100125383040336, -44457059978076, -1087096911]
def W4 : Co := [38433935635545624926772139239142946930688, 66374758512205004535940140430035935232, -6491699691472761202115554924075008, 158198126364374636800423728640, 200339879603512571281280, -30980404376642333664, 40921657098424, 1343027714]
def W5 : Co := [34075596546450143952263640876577516240896, -12491821861987925564423940248159072256, 1378516674020003147751562047857664, -40796979286205028924369637120, 24796959786038957133760, 8123033375127680112, -14819019992692, -362365637]
def W6 : Co := [8347950244053275760790922629732548722688, -32320686352749568693271820744477216768, 4135550022060009443254686143572992, -122390937858615086773108911360, 74390879358116871401280, 24369100125383040336, -44457059978076, -1087096911]
def W7 : Co := [38433935635545624926772139239142946930688, 66374758512205004535940140430035935232, -6491699691472761202115554924075008, 158198126364374636800423728640, 200339879603512571281280, -30980404376642333664, 40921657098424, 1343027714]
def W8 : Co := [34075596546450143952263640876577516240896, -12491821861987925564423940248159072256, 1378516674020003147751562047857664, -40796979286205028924369637120, 24796959786038957133760, 8123033375127680112, -14819019992692, -362365637]
def W9 : Co := []
def L0 : Six Co := ⟨(plus W0 W1),W3,[],[],[],W6⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],W7⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,(plus W1 W2),W8,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus (plus W3 W4) W9),W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],(plus W8 W9),(plus W6 W7),[],[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h9 : R 4 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1,w3,0,0,0,w6⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,w7⟩ (support b)+
    dot ⟨0,0,w5,w1+w2,w8,0⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4+w9,w5⟩ (support d)+
    dot ⟨0,w8+w9,w6+w7,0,0,0⟩ (support e)≤0 := by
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 5 a e) (h7 : R 5 b e) (h8 : R 4 c e) (h9 : R 4 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=5154779233214208000000000000000000000) (α:=163860122265413243904000000000000000000000) (by decide) affine f0 z.1
end C51
namespace C52
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-674571055755517368, -20803466995956, -390830634, -1167],[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000],[2334000000000000000],[1659428944244482632, -20803466995956, -390830634, -1167]⟩
def Q0 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1969715776977930528, -83213867983824, -1563322536, -4668],[-364284223022069472, -83213867983824, -1563322536, -4668],[310286832733447896, -62410400987868, -1172491902, -3501],[674571055755517368, 20803466995956, 390830634, 1167],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[2218269051318620352, 22324088010784, -1042215024, -3112],[-115730948681379648, 22324088010784, -1042215024, -3112],[248553274340689824, 105537955994608, 521107512, 1556],[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000]⟩
def Q2 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[2334000000000000000],[112116597406724352, 5599237878784, -432313024, -2112],[227847546088104000, -16724850132000, 609902000, 1000],[115730948681379648, -22324088010784, 1042215024, 3112]⟩
def Q3 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-112116597406724352, -5599237878784, 432313024, 2112],[2221883402593275648, -5599237878784, 432313024, 2112],[2334000000000000000],[2334000000000000000],[364284223022069472, 83213867983824, 1563322536, 4668],[115730948681379648, -22324088010784, 1042215024, 3112]⟩
def Q4 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W1 : Co := []
def W2 : Co := [2218269051318620352, 22324088010784, -1042215024, -3112]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [2446116597406724352, 5599237878784, -432313024, -2112]
def W6 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def W7 : Co := [426017781414827544, -84734488998652, -130276878, -389]
def W8 : Co := [136436676933965472, 99938718115824, 953420536, 3668]
def W9 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus (plus W2 W4) W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W1,W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],(plus W6 W7),W8⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w1,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (β:=233400000000000) (α:=7383375600000000000) (by decide) affine f2 z.2.2.1
end C52
namespace C53
def B : Int := 2334000000000000000
def P : Co := [244921325841936, -628571455567584, -163580264, 206536, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-674571055755517368, -20803466995956, -390830634, -1167],[-364284223022069472, -83213867983824, -1563322536, -4668],[1969715776977930528, -83213867983824, -1563322536, -4668],[2334000000000000000],[2334000000000000000],[1659428944244482632, -20803466995956, -390830634, -1167]⟩
def Q0 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1969715776977930528, -83213867983824, -1563322536, -4668],[-364284223022069472, -83213867983824, -1563322536, -4668],[310286832733447896, -62410400987868, -1172491902, -3501],[674571055755517368, 20803466995956, 390830634, 1167],[2334000000000000000],[2334000000000000000]⟩
def Q1 : Co := [2848761819666675360, 25236783730080, 54475560]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[2334000000000000000],[2221883402593275648, -5599237878784, 432313024, 2112],[-112116597406724352, -5599237878784, 432313024, 2112],[115730948681379648, -22324088010784, 1042215024, 3112],[364284223022069472, 83213867983824, 1563322536, 4668],[2334000000000000000]⟩
def Q2 : Co := [-2494151422793669440, 16282318975680, 53619760]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[2334000000000000000],[2334000000000000000],[2334000000000000000],[115730948681379648, -22324088010784, 1042215024, 3112],[227847546088104000, -16724850132000, 609902000, 1000],[112116597406724352, 5599237878784, -432313024, -2112]⟩
def Q3 : Co := [650525240645519360, -21890493137920, -65725440]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[-115730948681379648, 22324088010784, -1042215024, -3112],[2218269051318620352, 22324088010784, -1042215024, -3112],[2334000000000000000],[2334000000000000000],[364284223022069472, 83213867983824, 1563322536, 4668],[248553274340689824, 105537955994608, 521107512, 1556]⟩
def Q4 : Co := [-3853897457185200640, -44865393297920, -96845440]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H4) [7383375600000000000,233400000000000]=true := by decide +kernel
def W0 : Co := [1969715776977930528, -83213867983824, -1563322536, -4668]
def W1 : Co := []
def W2 : Co := [2085446725659310176, -105537955994608, -521107512, -1556]
def W3 : Co := []
def W4 : Co := []
def W5 : Co := [2449730948681379648, -22324088010784, 1042215024, 3112]
def W6 : Co := [1659428944244482632, -20803466995956, -390830634, -1167]
def W7 : Co := [558840107074137720, 43127555006740, -651384390, -1945]
def W8 : Co := [136436676933965472, 99938718115824, 953420536, 3668]
def W9 : Co := [2446116597406724352, 5599237878784, -432313024, -2112]
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus (plus W2 W4) W7),[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,(plus W1 W8),W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],(plus W6 W7),[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1+w8,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
end C53
namespace C54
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
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],(plus W5 W8),W1,W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨W9,[],[],[],W6,(plus W7 W8)⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5+w8,w1,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 3 d e) : False := by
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
end C54
namespace C55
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
def L0 : Six Co := ⟨(plus (plus W0 W1) W3),W6,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),W7,W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,(plus W1 W8),W2,[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],(plus W3 W9),W4,W5⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨(plus W8 W9),[],[],[],W6,W7⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0+w1+w3,w6,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,w7,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w1+w8,w2,0⟩ (support c)+
    dot ⟨0,0,0,w3+w9,w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h2 : R 1 b c) (h3 : R 0 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 3 c e) (h9 : R 3 d e) : False := by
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
end C55
end Five
