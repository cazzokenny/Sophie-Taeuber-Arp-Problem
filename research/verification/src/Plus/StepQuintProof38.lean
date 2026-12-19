import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I219
def B : Int := 340
def P : Co := [2049, -4140, 100]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[207, -10],[207, -10],[207, -10],[],[],[]⟩
def Q0 : Co := [17]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[300],[572],[272],[-225],[-225],[]⟩
def Q1 : Co := []
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[225],[290, 10],[272],[],[-207, 10],[]⟩
def Q2 : Co := [-34]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[225],[497],[272],[-18, -10],[-290, -10],[-65, -10]⟩
def Q3 : Co := [17]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[300],[640],[340],[],[-272],[-272]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [580, 20]=true := by decide +kernel
def W1 : Co := [207, -10]
def W2 : Co := [65, 10]
def W4 : Co := [207, -10]
def W5 : Co := [207, -10]
def W7 : Co := [75]
def W8 : Co := [18, 10]
def W9 : Co := [207, -10]
def L0 : Six Co := ⟨[],W1,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W2 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,W5,W8,[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W9,[],W5,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],[],(plus (plus W7 W8) W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 2 d e)
    (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w1,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w2+w4,0,0⟩ (support b)+
    dot ⟨w2,w5,w8,0,w1,0⟩ (support c)+
    dot ⟨w4,0,w9,0,w5,0⟩ (support d)+
    dot ⟨0,0,0,0,0,w7+w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 2 b e) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
    exact pay h1 h2 h4 h5 h7 h8 h9
      (val t W1) (val t W2) (val t W4) (val t W5) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=580) (β:=20) (by decide) affine (f2.hold z.2.2.1)
end I219

namespace I220
def B : Int := 15052140
def P : Co := [207364, -607828, 14265, 644, 4]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[9144690, -583785, -13320, -60],[9144690, -583785, -13320, -60],[9144690, -583785, -13320, -60],[],[],[]⟩
def Q0 : Co := [300098025, 4329900, 15300]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[13281300],[25323012],[12041712],[-9960975],[-9960975],[]⟩
def Q1 : Co := []
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[9960975],[17975845, -94050, -8880, -40],[8014870, -94050, -8880, -40],[-1129820, 489735, 4440, 20],[-9144690, 583785, 13320, 60],[]⟩
def Q2 : Co := [-216580000, -3848800, -13600]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[9960975],[22002687],[12041712],[],[-9144690, 583785, 13320, 60],[-8014870, 94050, 8880, 40]⟩
def Q3 : Co := [-83518025, -481100, -1700]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[13281300],[28333440],[15052140],[],[-12041712],[-12041712]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [25677180, 885420]=true := by decide +kernel
def W1 : Co := [8014870, -94050, -8880, -40]
def W2 : Co := [8014870, -94050, -8880, -40]
def W3 : Co := [1129820, -489735, -4440, -20]
def W4 : Co := [4026842, 94050, 8880, 40]
def W5 : Co := [8831155, 489735, 4440, 20]
def W7 : Co := [3320325]
def W9 : Co := [9960975]
def L0 : Six Co := ⟨[],(plus W1 W3),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W7,(plus W2 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],W5,[],W1,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W9,[],W3,W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],[],(plus W7 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 2 d e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w1+w3,0,0,0,0⟩ (support a)+
    dot ⟨0,0,w7,w2+w4,0,0⟩ (support b)+
    dot ⟨w2,0,w5,0,w1,0⟩ (support c)+
    dot ⟨w4,0,w9,0,w3,w5⟩ (support d)+
    dot ⟨0,0,0,0,0,w7+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h5 : R 2 c d) (h7 : R 2 b e) (h9 : R 2 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=25677180) (β:=885420) (by decide) affine (f2.hold z.2.2.1)
end I220

namespace I221
def B : Int := 90918174450671774439211277291145600000000000000
def P : Co := [2349329076131140436455009449, -2705013805787891088707213352, 2516505502506864154193692, -692637319692040098904, 15162456210195030, 18152049073256, -1721090468, -68712, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[47699878447584593935234534419872764871741768532, -2905683073278856352545088626848118565847978644, 1988865952417182934753651594453425878873492, -255971128793038290552780412093498026420, -46461334496411837501948741083754980, 8109352320877923525470983629028, 140780697416361255833237244, -39382155942984647748252],[80125546288688768216288322354978561992709162114, -3061820835529673722469349658578233202374826488, 2108054437698698010714023934105483334544134, -273794359180082072365507725398005477340, -49207581094466226500625090273276210, 8646428017155209216697738044256, 148507458299433004169752938, -41986269153270977923404],[32425667841104174281053787935105797120967393582, -156137762250817369924261031730114636526847844, 119188485281515075960372339652057455670642, -17823230387043781812727313304507450920, -2746246598054388998676349189521230, 537075696277285691226754415228, 7726760883071748336515694, -2604113210286330175152],[],[],[]⟩
def Q0 : Co := [1273183673677336682534036617313709836334136480576755026832129073584, -5397475123990975366937000903522214361390628894485455297156124624, 3024000716654001047843928548710801846493672453942238466843360, 90137284656894421181272367874042820062960871076532241120, -78251064311587042386354549378453573800031914011041040, 423384576601943865024348949297920581057896966896, 387432238487023259963654513758557399678040704]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[80221918632945683328715832903952000000000000000],[116879247934164027907538052531602336144966738613, 284748121111577206139727672489669731881451129, -139651032259750505807295879657184102706447, 10523091037128227200013163109852153845, 3376593829939792379458137702375055, -416110991387623807687482661573, -12014891704875068948762229, 2033199354887171411607],[41001396458416051594490308660275211806063902898, 1140566012137793436424022249963830009870293634, -756056005645561315456081117922598028095462, 92339103622431581650935579437734111370, 17738174052097140753621672162835030, -2980524767884390380281982984058, -54936826942037131243587234, 14482851550919663523822],[-47699878447584593935234534419872764871741768532, 2905683073278856352545088626848118565847978644, -1988865952417182934753651594453425878873492, 255971128793038290552780412093498026420, 46461334496411837501948741083754980, -8109352320877923525470983629028, -140780697416361255833237244, 39382155942984647748252],[-47699878447584593935234534419872764871741768532, 2905683073278856352545088626848118565847978644, -1988865952417182934753651594453425878873492, 255971128793038290552780412093498026420, 46461334496411837501948741083754980, -8109352320877923525470983629028, -140780697416361255833237244, 39382155942984647748252],[]⟩
def Q1 : Co := [-1949588160600968932020889342766095889597599188149716709905591793601, -37553450623446368180494445234727348296937787388360649559787154114, 14892976078730058966341703063482589380416124149539807569248585, 754864326811801778859923841196086608266232704886007058820, -381973841901582957094245532814876704299205062782622815, 358197746938773167106246846840284292759814407006, 1861949549421679486409177552460394335186856119]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[75877851475747976313047743871327124338902835715, -855817891026216230284294577474160277988842505, 616404973385810809648785238265413925389015, -81816012585303354450922416327881957525, -14361580222157348374163534460459975, 2564413776496766572594500322485, 42921935237162062294825005, -12449652196032492112215],[116879247934164027907538052531602336144966738613, 284748121111577206139727672489669731881451129, -139651032259750505807295879657184102706447, 10523091037128227200013163109852153845, 3376593829939792379458137702375055, -416110991387623807687482661573, -12014891704875068948762229, 2033199354887171411607],[90918174450671774439211277291145600000000000000],[],[-88701274906000645529724843080147976677805671430, 1765117061141062916121066376884288555977685010, -1232809946771621619297570476530827850778030, 163632025170606708901844832655763915050, 28723160444314696748327068920919950, -5128827552993533145189000644970, -85843870474324124589650010, 24899304392064984224430],[-41001396458416051594490308660275211806063902898, -1140566012137793436424022249963830009870293634, 756056005645561315456081117922598028095462, -92339103622431581650935579437734111370, -17738174052097140753621672162835030, 2980524767884390380281982984058, 54936826942037131243587234, -14482851550919663523822]⟩
def Q2 : Co := [-790613975430303717065301402397579873764048534029647305294781622144, 48772831237474814812393160434553002849608887058241645560556219984, -21003498896463914166176992143413680351558323101819329931111760, -945141262614410539437725719915365588005799290371628349920, 540155632399854113940724404516079017025265345392252640, -1172295932716536479980649480065016677946151175536, -2644622503449518380778513839976907897792213264]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[47699878447584593935234534419872764871741768532, -2905683073278856352545088626848118565847978644, 1988865952417182934753651594453425878873492, -255971128793038290552780412093498026420, -46461334496411837501948741083754980, 8109352320877923525470983629028, 140780697416361255833237244, -39382155942984647748252],[88701274906000645529724843080147976677805671430, -1765117061141062916121066376884288555977685010, 1232809946771621619297570476530827850778030, -163632025170606708901844832655763915050, -28723160444314696748327068920919950, 5128827552993533145189000644970, 85843870474324124589650010, -24899304392064984224430],[88701274906000645529724843080147976677805671430, -1765117061141062916121066376884288555977685010, 1232809946771621619297570476530827850778030, -163632025170606708901844832655763915050, -28723160444314696748327068920919950, 5128827552993533145189000644970, 85843870474324124589650010, -24899304392064984224430],[],[-32425667841104174281053787935105797120967393582, 156137762250817369924261031730114636526847844, -119188485281515075960372339652057455670642, 17823230387043781812727313304507450920, 2746246598054388998676349189521230, -537075696277285691226754415228, -7726760883071748336515694, 2604113210286330175152],[-32425667841104174281053787935105797120967393582, 156137762250817369924261031730114636526847844, -119188485281515075960372339652057455670642, 17823230387043781812727313304507450920, 2746246598054388998676349189521230, -537075696277285691226754415228, -7726760883071748336515694, 2604113210286330175152]⟩
def Q3 : Co := [1273183673677336682534036617313709836334136480576755026832129073584, -5397475123990975366937000903522214361390628894485455297156124624, 3024000716654001047843928548710801846493672453942238466843360, 90137284656894421181272367874042820062960871076532241120, -78251064311587042386354549378453573800031914011041040, 423384576601943865024348949297920581057896966896, 387432238487023259963654513758557399678040704]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[80221918632945683328715832903952000000000000000],[171140093083617457767927110195097600000000000000],[90918174450671774439211277291145600000000000000],[-25961073483492253468326775240456736144966738613, -284748121111577206139727672489669731881451129, 139651032259750505807295879657184102706447, -10523091037128227200013163109852153845, -3376593829939792379458137702375055, 416110991387623807687482661573, 12014891704875068948762229, -2033199354887171411607],[-116879247934164027907538052531602336144966738613, -284748121111577206139727672489669731881451129, 139651032259750505807295879657184102706447, -10523091037128227200013163109852153845, -3376593829939792379458137702375055, 416110991387623807687482661573, 12014891704875068948762229, -2033199354887171411607],[-36657329301218344578822219627650336144966738613, -284748121111577206139727672489669731881451129, 139651032259750505807295879657184102706447, -10523091037128227200013163109852153845, -3376593829939792379458137702375055, 416110991387623807687482661573, 12014891704875068948762229, -2033199354887171411607]⟩
def Q4 : Co := [193834788676599284018117510536256090693374761025853961536115268577, -424430366046495898024713392781225829889841880910085406456816622, 62521384425853104147431982509487278154854044395045428176455, 10002366488819918215257142971193339613644843332556808860, -1679661875097072073769772944295165125996454587547745, -32670967426124417174295265371108776929457165262, 7808477053792374442027259999398763249275737]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [153972602496167081535581921953651872000000000000, 53481279088630455552477221935968000000000000]=true := by decide +kernel
def W0 : Co := [32425667841104174281053787935105797120967393582, -156137762250817369924261031730114636526847844, 119188485281515075960372339652057455670642, -17823230387043781812727313304507450920, -2746246598054388998676349189521230, 537075696277285691226754415228, 7726760883071748336515694, -2604113210286330175152]
def W2 : Co := [28177973028163382377813209451454359467161067183, 2049865182252640122260794049373958287859136139, -1372460979031372125104866356188011953484477, 174155116207734936101857995765616068895, 32099754274254489127785206623295005, -5544938544381156952876483306543, -97858762179199193538412239, 26932503746952155636037]
def W3 : Co := [47699878447584593935234534419872764871741768532, -2905683073278856352545088626848118565847978644, 1988865952417182934753651594453425878873492, -255971128793038290552780412093498026420, -46461334496411837501948741083754980, 8109352320877923525470983629028, 140780697416361255833237244, -39382155942984647748252]
def W4 : Co := [8575728617311877313436520725169414685096509316, 1296703774388610806348283281693944646397141478, -875244490927076391416453457574655483766104, 110162334009475363463662892742241562290, 20484420650151529752298021352356260, -3517600464161676071508737399286, -62663587825108879580102928, 17086964761205993698974]
def W5 : Co := [47699878447584593935234534419872764871741768532, -2905683073278856352545088626848118565847978644, 1988865952417182934753651594453425878873492, -255971128793038290552780412093498026420, -46461334496411837501948741083754980, 8109352320877923525470983629028, 140780697416361255833237244, -39382155942984647748252]
def W7 : Co := [4344067157197707015668089032624875661097164285, 855817891026216230284294577474160277988842505, -616404973385810809648785238265413925389015, 81816012585303354450922416327881957525, 14361580222157348374163534460459975, -2564413776496766572594500322485, -42921935237162062294825005, 12449652196032492112215]
def W8 : Co := [49916777992255722844720968630870388193936097102, -1140566012137793436424022249963830009870293634, 756056005645561315456081117922598028095462, -92339103622431581650935579437734111370, -17738174052097140753621672162835030, 2980524767884390380281982984058, 54936826942037131243587234, -14482851550919663523822]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,W2,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W5,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W8),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 1 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w7,w2,w0+w4,0,0⟩ (support b)+
    dot ⟨0,w8,0,0,w5,w2⟩ (support c)+
    dot ⟨w4,w5,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 4 c d) (h7 : R 1 b e) (h8 : R 1 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=153972602496167081535581921953651872000000000000) (β:=53481279088630455552477221935968000000000000) (by decide) affine (f2.hold z.2.2.1)
end I221

namespace I222
def B : Int := 72725878732710000000
def P : Co := [64880279772688, -128828756763488, 92709991608, -20416568, 1273]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[40861050030110857056, 31474616271427008, -15502890242952, 1244169096],[63739510152833842304, -57806733656282028, 24403762414332, -1824345211],[22878460122722985248, -89281349927709036, 39906652657284, -3068514307],[],[],[]⟩
def Q0 : Co := [773241127304715886848384, 961289168411903626608, -101966632229152176]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[64169892999450000000],[93546963799615543616, 284291861064572088, -110819085800472, 8625366806],[45756920245445970496, -178562699855418072, 79813305314568, -6137028614],[-40861050030110857056, -31474616271427008, 15502890242952, -1244169096],[-40861050030110857056, -31474616271427008, 15502890242952, -1244169096],[]⟩
def Q1 : Co := [-508968832111877530266368, 26564959876664874471584, -2706342788267091248]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[47790043554169573120, 462854560919990160, -190632391115040, 14762395420],[93546963799615543616, 284291861064572088, -110819085800472, 8625366806],[72725878732710000000],[],[-45756920245445970496, 178562699855418072, -79813305314568, 6137028614],[-45756920245445970496, 178562699855418072, -79813305314568, 6137028614]⟩
def Q2 : Co := [-4285109024795657423771904, -18892208506943721142848, 1916758226215738956]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[40861050030110857056, 31474616271427008, -15502890242952, 1244169096],[86617970275556827552, -147088083583991064, 64310415071616, -4892859518],[45756920245445970496, -178562699855418072, 79813305314568, -6137028614],[],[-22878460122722985248, 89281349927709036, -39906652657284, 3068514307],[-22878460122722985248, 89281349927709036, -39906652657284, 3068514307]⟩
def Q3 : Co := [773241127304715886848384, 961289168411903626608, -101966632229152176]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[64169892999450000000],[136895771732160000000],[72725878732710000000],[-20821085066905543616, -284291861064572088, 110819085800472, -8625366806],[-93546963799615543616, -284291861064572088, 110819085800472, -8625366806],[-29377070800165543616, -284291861064572088, 110819085800472, -8625366806]⟩
def Q4 : Co := [3247595602298103180341504, -9595329706544960581952, 993517826509656644]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [121751676984289800000, 42779928666300000]=true := by decide +kernel
def W0 : Co := [22878460122722985248, -89281349927709036, 39906652657284, -3068514307]
def W2 : Co := [6928993524058716064, 431379944648563152, -175129500872088, 13518226324]
def W3 : Co := [40861050030110857056, 31474616271427008, -15502890242952, 1244169096]
def W4 : Co := [22878460122722985248, -89281349927709036, 39906652657284, -3068514307]
def W5 : Co := [40861050030110857056, 31474616271427008, -15502890242952, 1244169096]
def W7 : Co := [16379849445280426880, -462854560919990160, 190632391115040, -14762395420]
def W8 : Co := [26968958487264029504, 178562699855418072, -79813305314568, 6137028614]
def L0 : Six Co := ⟨W0,[],W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,W2,(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],[],[],(plus W2 W5)⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,[],W5,[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W8),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 1 b e) (h8 : R 1 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,0,w3,0,0,0⟩ (support a)+
    dot ⟨0,w7,w2,w0+w4,0,0⟩ (support b)+
    dot ⟨0,w8,0,0,0,w2+w5⟩ (support c)+
    dot ⟨w4,0,w5,0,0,w3⟩ (support d)+
    dot ⟨0,0,0,0,w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 3 b d) (h5 : R 5 c d) (h7 : R 1 b e) (h8 : R 1 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=121751676984289800000) (β:=42779928666300000) (by decide) affine (f1.hold z.2.1)
end I222

namespace I223
def B : Int := 66773152908
def P : Co := [252769, -320984, 3618, 184, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[38149507550, -232902306, 19974822, 68642],[58873850992, -236533812, 15074640, 40660],[20724343442, -3631506, -4900182, -27982],[],[],[]⟩
def Q0 : Co := [511436090136664, -18423835691968, -65305175096]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[58917487860],[84719088993, 1614562803, 29962233, 102963],[46569581443, 1847465109, 9987411, 34321],[-38149507550, 232902306, -19974822, -68642],[-38149507550, 232902306, -19974822, -68642],[]⟩
def Q1 : Co := [-4750850321457856, -63759051387248, -160198621576]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[38149507550, -232902306, 19974822, 68642],[60523440659, -123714165, 187047, -21643],[60523440659, -123714165, 187047, -21643],[],[-20724343442, 3631506, 4900182, 27982],[-20724343442, 3631506, 4900182, 27982]⟩
def Q2 : Co := [511436090136664, -18423835691968, -65305175096]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[38149507550, -232902306, 19974822, 68642],[84719088993, 1614562803, 29962233, 102963],[66773152908],[],[-60523440659, 123714165, -187047, 21643],[-22373933109, -109188141, 19787775, 90285]⟩
def Q3 : Co := [-3335519506172161, 28877789960530, 110585522495]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[58917487860],[125690640768],[66773152908],[-17945936085, -1614562803, -29962233, -102963],[-84719088993, -1614562803, -29962233, -102963],[-25801601133, -1614562803, -29962233, -102963]⟩
def Q4 : Co := [7063497647356689, 71728932810654, 180223449273]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [113907143196, 3927832524]=true := by decide +kernel
def W0 : Co := [20724343442, -3631506, -4900182, -27982]
def W1 : Co := [38149507550, -232902306, 19974822, 68642]
def W2 : Co := [1649589667, 112819647, -14887593, -62303]
def W4 : Co := [24195648334, 1738276968, 29775186, 124606]
def W5 : Co := [38149507550, -232902306, 19974822, 68642]
def W7 : Co := [20767980310, 232902306, -19974822, -68642]
def W9 : Co := [20203571465, -1847465109, -9987411, -34321]
def L0 : Six Co := ⟨W0,[],W1,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W7,[],(plus (plus W0 W2) W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,W5,[],[],[],W1⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W4,W9,[],[],W5,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],(plus W7 W9),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 1 d e)
    (w0 : Rat) (w1 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z1 : 0≤w1) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨w0,0,w1,0,0,0⟩ (support a)+
    dot ⟨0,w7,0,w0+w2+w4,0,0⟩ (support b)+
    dot ⟨w2,w5,0,0,0,w1⟩ (support c)+
    dot ⟨w4,w9,0,0,w5,0⟩ (support d)+
    dot ⟨0,0,0,0,w7+w9,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 2 a c) (h2 : R 3 b c) (h4 : R 3 b d) (h5 : R 1 c d) (h7 : R 1 b e) (h9 : R 1 d e) : False := by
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
    exact pay h0 h1 h2 h4 h5 h7 h9
      (val t W0) (val t W1) (val t W2) (val t W4) (val t W5) (val t W7) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W1) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=113907143196) (β:=3927832524) (by decide) affine (f1.hold z.2.1)
end I223

end Quint05
