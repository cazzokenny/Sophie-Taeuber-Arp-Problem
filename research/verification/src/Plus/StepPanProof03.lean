import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I12
def B : Int := 11765368800000000000000
def P : Co := [-38479332790812519, 112233289635108594, -499468951669185, 22158081180, 93273415, 18514, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[9917154412797168174474, 105410961739959383430, -10739711518838460, -20614791769940, -3821550830, -198674],[13456209300312613582998, 29641097960965181610, -100024508676420, -4424769370380, -870271410, -46398],[4190144677808409055332, 15838942373976787740, -66683005784280, -2949846246920, -580180940, -30932],[],[],[]⟩
def Q0 : Co := [96060956531863391660841120, -29626987221322686046080, -25987112078927900480, -4331591267665280, -212744029280]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[19991682712484554591476, 75769863778994201820, -10639687010162040, -16190022399560, -2951279420, -152276],[23530737600000000000000],[11765368800000000000000],[-10841261606398584087237, -52705480869979691715, 5369855759419230, 10307395884970, 1910775415, 99337],[-14380316493914029495761, 23064382909014510105, -5269831250742810, -5882626514590, -1040504005, -52939],[-3539054887515445408524, 75769863778994201820, -10639687010162040, -16190022399560, -2951279420, -152276]⟩
def Q1 : Co := [46287051685282615689907920, -3599998068754757537280, -7674526430582707680, -1386479133444480, -70653018480]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10841261606398584087237, 52705480869979691715, -5369855759419230, -10307395884970, -1910775415, -99337],[22606630406398584087237, 52705480869979691715, -5369855759419230, -10307395884970, -1910775415, -99337],[11765368800000000000000],[-1690840500312613582998, -29641097960965181610, 100024508676420, 4424769370380, 870271410, 46398],[-13456209300312613582998, -29641097960965181610, 100024508676420, 4424769370380, 870271410, 46398],[-3539054887515445408524, 75769863778994201820, -10639687010162040, -16190022399560, -2951279420, -152276]⟩
def Q2 : Co := [46287051685282615689907920, -3599998068754757537280, -7674526430582707680, -1386479133444480, -70653018480]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[9266064622504204527666, 13802155586988393870, -33341502892140, -1474923123460, -290090470, -15466],[13456209300312613582998, 29641097960965181610, -100024508676420, -4424769370380, -870271410, -46398],[11765368800000000000000],[],[-4190144677808409055332, -15838942373976787740, 66683005784280, 2949846246920, 580180940, 30932],[-4190144677808409055332, -15838942373976787740, 66683005784280, 2949846246920, 580180940, 30932]⟩
def Q3 : Co := [13859338302825328204873920, 342938295062246718720, -1866053684810871680, -363566581748480, -19135772480]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[23530737600000000000000],[23530737600000000000000],[3539054887515445408524, -75769863778994201820, 10639687010162040, 16190022399560, 2951279420, 152276],[-9917154412797168174474, -105410961739959383430, 10739711518838460, 20614791769940, 3821550830, 198674],[-9917154412797168174474, -105410961739959383430, 10739711518838460, 20614791769940, 3821550830, 198674],[]⟩
def Q4 : Co := [-202494398205253951245530880, 36484045063769954401920, 43202218624904187520, 7468116116302720, 373185838720]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [26107353367200000000000, 11765368800000000000]=true := by decide +kernel
def W1 : Co := [651089790292963646808, 91608806152970989560, -10706370015946320, -19139868646480, -3531460360, -183208]
def W2 : Co := [8226313912484554591476, 75769863778994201820, -10639687010162040, -16190022399560, -2951279420, -152276]
def W3 : Co := [9266064622504204527666, 13802155586988393870, -33341502892140, -1474923123460, -290090470, -15466]
def W5 : Co := [7575224122191590944668, -15838942373976787740, 66683005784280, 2949846246920, 580180940, 30932]
def W6 : Co := [3539054887515445408524, -75769863778994201820, 10639687010162040, 16190022399560, 2951279420, 152276]
def W7 : Co := [9150421106085970504239, 23064382909014510105, -5269831250742810, -5882626514590, -1040504005, -52939]
def W8 : Co := [924107193601415912763, -52705480869979691715, 5369855759419230, 10307395884970, 1910775415, 99337]
def L0 : Six Co := ⟨W6,W1,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],[],W2,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W2,[],[],[],(plus W1 W5),W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W5,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W6,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e)
    (w1 : Rat) (w2 : Rat) (w3 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat)
    (z1 : 0≤w1) (z2 : 0≤w2) (z3 : 0≤w3) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w6,w1,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,0,w2,0,w7⟩ (support b)+
    dot ⟨w2,0,0,0,w1+w5,w8⟩ (support c)+
    dot ⟨0,w5,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,w7+w8,w6,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h1) z1
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 3 b c) (h3 : R 2 a d) (h5 : R 4 c d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=26107353367200000000000) (β:=11765368800000000000) (by decide) affine (f3.hold z.2.2.2.1)
end I12

namespace I13
def B : Int := 14481363283540158000000000000000000000
def P : Co := [-2712398081823838419369984, 8260577865643682298630144, 37840261174131083561984, -12852135251584024320, -182207120059840, 17415669552, 462308, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[15796116860296843722823202426384891904, 125834932698631301919455452467826688, -40021707847904812105596967311360, -580668243216958192117173760, 54175939607802431108160, 1445291443953314768, 9397235660736],[15796116860296843722823202426384891904, 125834932698631301919455452467826688, -40021707847904812105596967311360, -580668243216958192117173760, 54175939607802431108160, 1445291443953314768, 9397235660736],[4628150439655717439703569823645474816, 88591196164147101856394032411185152, -26138017227922202947543156093440, -389796190696812666509463040, 35210218090424254220640, 944380248112651472, 6151090778994],[],[],[]⟩
def Q0 : Co := [3805103849795368534691388384574507788902390865920, -1096233735607777827975464902799600669812684800, -16499666035434145088643042543290831795200, 1478697529869112655508903341878137600, 39755913242038042989358217405600, 259235271567161944423690440]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[12824664852090642141559816301369708544, 18621868267242100031530710028320768, -6941845309991304579026905608960, -95436026260072762803855360, 9482860758689088443760, 250455597920331648, 1623072440871],[27306028135630800141559816301369708544, 18621868267242100031530710028320768, -6941845309991304579026905608960, -95436026260072762803855360, 9482860758689088443760, 250455597920331648, 1623072440871],[14481363283540158000000000000000000000],[-1484781819588955155946421735159611392, -24346445580204794775374280037761024, 9255793746655072772035874145280, 127248035013430350405140480, -12643814344918784591680, -333940797227108864, -2164096587828],[-15966145103129113155946421735159611392, -24346445580204794775374280037761024, 9255793746655072772035874145280, 127248035013430350405140480, -12643814344918784591680, -333940797227108864, -2164096587828],[-4798178682487986872826789132420194304, 12897290954279405287687140018880512, -4627896873327536386017937072640, -63624017506715175202570240, 6321907172459392295840, 166970398613554432, 1082048293914]⟩
def Q1 : Co := [-82465653855417745776791795778837501769918955520, 33324347526088383149736162364142264917708800, 443780452164556299502263333629521971200, -45895646972620674523684480660825600, -1206081828344656471157714833600, -7805523402414654196262640]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[24164547884592329127173210867579805696, 12897290954279405287687140018880512, -4627896873327536386017937072640, -63624017506715175202570240, 6321907172459392295840, 166970398613554432, 1082048293914],[28962726567080316000000000000000000000],[14481363283540158000000000000000000000],[-12824664852090642141559816301369708544, -18621868267242100031530710028320768, 6941845309991304579026905608960, 95436026260072762803855360, -9482860758689088443760, -250455597920331648, -1623072440871],[-17622843534578629014386605433789902848, -5724577312962694743843570009440256, 2313948436663768193008968536320, 31812008753357587601285120, -3160953586229696147920, -83485199306777216, -541024146957],[-4798178682487986872826789132420194304, 12897290954279405287687140018880512, -4627896873327536386017937072640, -63624017506715175202570240, 6321907172459392295840, 166970398613554432, 1082048293914]⟩
def Q2 : Co := [-82465653855417745776791795778837501769918955520, 33324347526088383149736162364142264917708800, 443780452164556299502263333629521971200, -45895646972620674523684480660825600, -1206081828344656471157714833600, -7805523402414654196262640]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[11167966420641126283119632602739417088, 37243736534484200063061420056641536, -13883690619982609158053811217920, -190872052520145525607710720, 18965721517378176887520, 500911195840663296, 3246144881742],[15966145103129113155946421735159611392, 24346445580204794775374280037761024, -9255793746655072772035874145280, -127248035013430350405140480, 12643814344918784591680, 333940797227108864, 2164096587828],[14481363283540158000000000000000000000],[],[-4628150439655717439703569823645474816, -88591196164147101856394032411185152, 26138017227922202947543156093440, 389796190696812666509463040, -35210218090424254220640, -944380248112651472, -6151090778994],[-4628150439655717439703569823645474816, -88591196164147101856394032411185152, 26138017227922202947543156093440, 389796190696812666509463040, -35210218090424254220640, -944380248112651472, -6151090778994]⟩
def Q3 : Co := [-1809125316737190972176148743479720450292192747520, 581496745270276844188517873276284227107788800, 8402376111240897455102659298936666291200, -789882241064231562907202398320185600, -21067882663869457014349235693600, -137018307363619225682981640]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[28962726567080316000000000000000000000],[28962726567080316000000000000000000000],[4798178682487986872826789132420194304, -12897290954279405287687140018880512, 4627896873327536386017937072640, 63624017506715175202570240, -6321907172459392295840, -166970398613554432, -1082048293914],[-11167966420641126283119632602739417088, -37243736534484200063061420056641536, 13883690619982609158053811217920, 190872052520145525607710720, -18965721517378176887520, -500911195840663296, -3246144881742],[-15796116860296843722823202426384891904, -125834932698631301919455452467826688, 40021707847904812105596967311360, 580668243216958192117173760, -54175939607802431108160, -1445291443953314768, -9397235660736],[]⟩
def Q4 : Co := [-1831047225347342070961656049537112335070360207360, 448088295285324217487474704795031912869478400, 7209729019864135034535856577095121561600, -597023994859639743554331982236300800, -16275866921479273032693552044800, -106605917398713410348183520]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [32362950666055545098400000000000000000, 1448136328354015800000000000000000]=true := by decide +kernel
def W2 : Co := [9683184601052171127173210867579805696, 12897290954279405287687140018880512, -4627896873327536386017937072640, -63624017506715175202570240, 6321907172459392295840, 166970398613554432, 1082048293914]
def W3 : Co := [11167966420641126283119632602739417088, 37243736534484200063061420056641536, -13883690619982609158053811217920, -190872052520145525607710720, 18965721517378176887520, 500911195840663296, 3246144881742]
def W4 : Co := [9683184601052171127173210867579805696, 12897290954279405287687140018880512, -4627896873327536386017937072640, -63624017506715175202570240, 6321907172459392295840, 166970398613554432, 1082048293914]
def W6 : Co := [4628150439655717439703569823645474816, 88591196164147101856394032411185152, -26138017227922202947543156093440, -389796190696812666509463040, 35210218090424254220640, 944380248112651472, 6151090778994]
def W7 : Co := [1656698431449515858440183698630291456, -18621868267242100031530710028320768, 6941845309991304579026905608960, 95436026260072762803855360, -9482860758689088443760, -250455597920331648, -1623072440871]
def W8 : Co := [11339883032501686985613394566210097152, -5724577312962694743843570009440256, 2313948436663768193008968536320, 31812008753357587601285120, -3160953586229696147920, -83485199306777216, -541024146957]
def W9 : Co := [170028242832269433123219308774719488, -101488487118426507144081172430065664, 30765914101249739333561093166080, 453420208203527841712033280, -41532125262883646516480, -1111350646726205904, -7233139072908]
def L0 : Six Co := ⟨[],W6,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],[],[],W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],W2,[],W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,W4,[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),W9,W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 0 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨0,w6,w3,0,0,0⟩ (support a)+
    dot ⟨w2,0,0,0,w4,w7⟩ (support b)+
    dot ⟨0,0,0,w2,0,w8⟩ (support c)+
    dot ⟨w9,w4,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,w7+w8,w9,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 0 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h6 : R 1 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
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
    exact pay h2 h3 h4 h6 h7 h8 h9
      (val t W2) (val t W3) (val t W4) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=32362950666055545098400000000000000000) (β:=1448136328354015800000000000000000) (by decide) affine (f1.hold z.2.1)
end I13

namespace I14
def B : Int := 60
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[20, -2],[66],[60],[],[],[]⟩
def Q0 : Co := [-40]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[66],[66],[46, 2],[-20, 2],[-20, 2],[]⟩
def Q1 : Co := [40]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[73],[113],[40],[-26],[-66],[]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[80],[120],[60],[-6],[-66],[-40]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[120],[120],[40],[-73],[-73],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [138, 6]=true := by decide +kernel
def W0 : Co := [46, 2]
def W2 : Co := [40]
def W3 : Co := [14, -2]
def W4 : Co := [6, 2]
def W5 : Co := [47]
def W8 : Co := [40]
def W9 : Co := [7]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W3 W4),(plus W5 W9)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W9,W8,[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,0,w2,0⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4,w5+w9⟩ (support d)+
    dot ⟨0,0,w9,w8,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 5 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=138) (β:=6) (by decide) affine (f1.hold z.2.1)
end I14

namespace I15
def B : Int := 1000
def P : Co := [-319, 582, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[600],[800],[800],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1373, 3],[1609, -1],[1000],[-600],[-836, 4],[-236, 4]⟩
def Q1 : Co := [80]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1764, 4],[2000],[1000],[-609, 1],[-1609, 1],[-236, 4]⟩
def Q2 : Co := [80]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[600],[1600],[1000],[],[-800],[-200]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[2000],[2000],[236, -4],[-600],[-600],[]⟩
def Q4 : Co := [-160]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [2310, 10]=true := by decide +kernel
def W2 : Co := [764, 4]
def W3 : Co := [600]
def W4 : Co := [764, 4]
def W6 : Co := [200]
def W7 : Co := [773, 3]
def W8 : Co := [391, 1]
def W9 : Co := [36, -4]
def L0 : Six Co := ⟨W6,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],W2,[],W4,[],W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],(plus W7 W8),(plus W6 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 0 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w6 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z6 : 0≤w6) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w6,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2,0,w4,0,w7⟩ (support b)+
    dot ⟨0,0,0,0,w2,w8⟩ (support c)+
    dot ⟨w4+w9,0,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,w7+w8,w6+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h6 : R 0 a e) (h7 : R 5 b e) (h8 : R 5 c e) (h9 : R 0 d e) : False := by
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
    exact pay h2 h3 h4 h6 h7 h8 h9
      (val t W2) (val t W3) (val t W4) (val t W6) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=2310) (β:=10) (by decide) affine (f1.hold z.2.1)
end I15

end Pan04
