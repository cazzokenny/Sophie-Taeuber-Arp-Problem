import Plus.StepQuintPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 20000000
variable {s : Int} {a b c d e p q : Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I187
def B : Int := 41347611315419559733171170000000000
def P : Co := [-2497704579167779033781, 3402969066289239748632, -54555356300239169085, 4489053037682360, 10803121796385, 2202544752, 130321]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[9415766276520861994047438970069758, 9407428357813660499938611176370, 35808862016938429247300940220, -11874866454710112981587340, -6104888914758391814010, -535947024737304806],[36753172872720270239563393947525220, -32014011904995865434095610606350, 18091403795851885771182280500, 2842164138156647300861800, -960037292394741452600, -130420275004797690],[36753172872720270239563393947525220, -32014011904995865434095610606350, 18091403795851885771182280500, 2842164138156647300861800, -960037292394741452600, -130420275004797690],[],[],[]⟩
def Q0 : Co := [-441532104080917047905380845147303670433514492, 952768972708175941708980308060891137932816, -238410821880205590922854719906415515288, -186594109364945279568194190801690896, -19233450038572715479918054095212]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[24715704704393853357329326715158834, 116572433186620688681637154741810, 71243778459111516199538259660, -41308927640443633546485620, -16394592159485692536830, -1347000524202319038],[36753172872720270239563393947525220, -32014011904995865434095610606350, 18091403795851885771182280500, 2842164138156647300861800, -960037292394741452600, -130420275004797690],[27337406596199408245515954977455462, -41421440262809525934034221782720, -17717458221086543476118659720, 14717030592866760282449140, 5144851622363650361410, 405526749732507116],[-9415766276520861994047438970069758, -9407428357813660499938611176370, -35808862016938429247300940220, 11874866454710112981587340, 6104888914758391814010, 535947024737304806],[-9415766276520861994047438970069758, -9407428357813660499938611176370, -35808862016938429247300940220, 11874866454710112981587340, 6104888914758391814010, 535947024737304806],[]⟩
def Q1 : Co := [6560446556010027964627042843263903832584354464, 5005328913979484011387602922223442921027328, -1277619324845753321144714413514901420704, -1454079308041405114170783227341763968, -171618269394887689611368453639296]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[36483186454781964470445150000000000],[61753372916868718414574736203091961, 751827579186060273697982679628315, -340172770381285873135391266710, -85868529064659283991129930, 10260602639994228985405, 1937541986623977423],[25270186462086753944129586203091961, 751827579186060273697982679628315, -340172770381285873135391266710, -85868529064659283991129930, 10260602639994228985405, 1937541986623977423],[-24715704704393853357329326715158834, -116572433186620688681637154741810, -71243778459111516199538259660, 41308927640443633546485620, 16394592159485692536830, 1347000524202319038],[-24715704704393853357329326715158834, -116572433186620688681637154741810, -71243778459111516199538259660, 41308927640443633546485620, 16394592159485692536830, 1347000524202319038],[]⟩
def Q2 : Co := [58970223077296868911856238747303098201170562036, 11730110085268126856136693972695168127634672, -28364580202578575626200420784343513402296, 385352128208951618410553156893933968, 680900103866460563985546577193796]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[24715704704393853357329326715158834, 116572433186620688681637154741810, 71243778459111516199538259660, -41308927640443633546485620, -16394592159485692536830, -1347000524202319038],[49985891166480607301458912918250795, 868400012372680962379619834370125, -268928991922174356935853007050, -127177456705102917537615550, -6133989519491463551425, 590541462421658385],[41347611315419559733171170000000000],[],[-36753172872720270239563393947525220, 32014011904995865434095610606350, -18091403795851885771182280500, -2842164138156647300861800, 960037292394741452600, 130420275004797690],[-12037468168326416882234067232366386, 148586445091616554115732765348160, 53152374663259630428355979160, -44151091778600280847347420, -15434554867090951084230, -1216580249197521348]⟩
def Q3 : Co := [162703446594274847178006151599854764011260519225, -148405630915891169058148164135964457108004650, 19562350976169788181798310791100257339500, 4730512010998629634662607506778133850, -298855788556989444292087650436725]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[36483186454781964470445150000000000],[77830797770201524203616320000000000],[41347611315419559733171170000000000],[-8638279851061047568287742918250795, -868400012372680962379619834370125, 268928991922174356935853007050, 127177456705102917537615550, 6133989519491463551425, -590541462421658385],[-49985891166480607301458912918250795, -868400012372680962379619834370125, 268928991922174356935853007050, 127177456705102917537615550, 6133989519491463551425, -590541462421658385],[-25270186462086753944129586203091961, -751827579186060273697982679628315, 340172770381285873135391266710, 85868529064659283991129930, -10260602639994228985405, -1937541986623977423]⟩
def Q4 : Co := [-227792584123500827006584052345274462374581921233, 130717422943935382248914886932984954921409834, 10318259373134746356469679126664572998788, -3475190721801230859334183245528612954, -191192595876010714602172419022563]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [69974751620271807854313797700000000, 24322124303187976313630100000000]=true := by decide +kernel
def W0 : Co := [27337406596199408245515954977455462, -41421440262809525934034221782720, -17717458221086543476118659720, 14717030592866760282449140, 5144851622363650361410, 405526749732507116]
def W2 : Co := [12037468168326416882234067232366386, -148586445091616554115732765348160, -53152374663259630428355979160, 44151091778600280847347420, 15434554867090951084230, 1216580249197521348]
def W3 : Co := [9415766276520861994047438970069758, 9407428357813660499938611176370, 35808862016938429247300940220, -11874866454710112981587340, -6104888914758391814010, -535947024737304806]
def W4 : Co := [15299938427872991363281887745089076, 107165004828807028181698543565440, 35434916442173086952237319440, -29434061185733520564898280, -10289703244727300722820, -811053499465014232]
def W5 : Co := [13232718293760337061895518970725575, 900414024277676827813715444976475, -287020395718026242707035287550, -130019620843259564838477350, -5173952227096722098825, 720961737426456075]
def W8 : Co := [11767481750388111113115823284841166, -116572433186620688681637154741810, -71243778459111516199538259660, 41308927640443633546485620, 16394592159485692536830, 1347000524202319038]
def W9 : Co := [16077424853332805789041583796908039, -751827579186060273697982679628315, 340172770381285873135391266710, 85868529064659283991129930, -10260602639994228985405, -1937541986623977423]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,W9,[],[],(plus W3 W4),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W9,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2+w5,0,0⟩ (support c)+
    dot ⟨w5,w9,0,0,w3+w4,0⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 1 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=69974751620271807854313797700000000) (β:=24322124303187976313630100000000) (by decide) affine (f1.hold z.2.1)
end I187

namespace I188
def B : Int := 147889141243200000
def P : Co := [-45894082584231, 51253721329158, -271131514785, -380442060, 1504935, 2598, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[36253135776044754, 1699288559220690, 110006401860, -16599857580, -24624630, -9222],[120555897615752004, 545499079781958, -999518500656, -7438485708, -9101124, -3114],[120555897615752004, 545499079781958, -999518500656, -7438485708, -9101124, -3114],[],[],[]⟩
def Q0 : Co := [108339000838456970988, 212026182178432536, -393264808546176, -1040754170520, -469381356]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[83371777260022377, 849644279610345, 55003200930, -8299928790, -12312315, -4611],[167674539099729627, -304145199828387, -1054521701586, 861443082, 3211191, 1497],[84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[-36253135776044754, -1699288559220690, -110006401860, 16599857580, 24624630, 9222],[]⟩
def Q1 : Co := [-83424397666798534500, 172770511548057804, 1714932468032364, 2502823822308, 957575592]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[130490418744000000],[214793180583707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108],[-83371777260022377, -849644279610345, -55003200930, 8299928790, 12312315, 4611],[-83371777260022377, -849644279610345, -55003200930, 8299928790, 12312315, 4611],[]⟩
def Q2 : Co := [-83424397666798534500, 172770511548057804, 1714932468032364, 2502823822308, 957575592]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[130490418744000000],[248531235142297086, 269048268361728, -1036187301276, -1905199848, -892914, -40],[118040816398297086, 269048268361728, -1036187301276, -1905199848, -892914, -40],[-2515081217454918, -276450811420230, -36668800620, 5533285860, 8208210, 3074],[-120555897615752004, -545499079781958, 999518500656, 7438485708, 9101124, 3114],[-84302761839707250, 1153789479438732, 1109524902516, -9161371872, -15523506, -6108]⟩
def Q3 : Co := [82316120896675429344, -495615293577376128, -2699200113349824, -3524349754752, -1285128736]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[130490418744000000],[278379559987200000],[147889141243200000],[],[-120555897615752004, -545499079781958, 999518500656, 7438485708, 9101124, 3114],[-118040816398297086, -269048268361728, 1036187301276, 1905199848, 892914, 40]⟩
def Q4 : Co := [-23806326401535331332, -61951911697172016, -337400014168728, -440543719344, -160641092]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H3) [289688729611680000, 869936124960000]=true := by decide +kernel
def W0 : Co := [84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108]
def W2 : Co := [84302761839707250, -1153789479438732, -1109524902516, 9161371872, 15523506, 6108]
def W3 : Co := [33738054558589836, 1422837747800460, 73337601240, -11066571720, -16416420, -6148]
def W4 : Co := [47118641483977623, -849644279610345, -55003200930, 8299928790, 12312315, 4611]
def W5 : Co := [47118641483977623, -849644279610345, -55003200930, 8299928790, 12312315, 4611]
def W6 : Co := [2515081217454918, 276450811420230, 36668800620, -5533285860, -8208210, -3074]
def W9 : Co := [127975337526545082, -276450811420230, -36668800620, 5533285860, 8208210, 3074]
def L0 : Six Co := ⟨W0,(plus W3 W6),[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],W9,[],W3,(plus W4 W5)⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],W6,W9⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z9 : 0≤w9) :
    dot ⟨w0,w3+w6,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,w2,0,0⟩ (support c)+
    dot ⟨0,0,w9,0,w3,w4+w5⟩ (support d)+
    dot ⟨0,0,0,0,w6,w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h9 : R 2 d e) : False := by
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
    exact pay h0 h2 h3 h4 h5 h6 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W5) (val t W6) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W6) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=289688729611680000) (β:=869936124960000) (by decide) affine (f3.hold z.2.2.2.1)
end I188

namespace I189
def B : Int := 1603100
def P : Co := [421396, -793820, 2053, 6]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[463342, -5731, -6],[1219014, -6747, -12],[1219014, -6747, -12],[],[],[]⟩
def Q0 : Co := [319549, 306]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[1060875],[1816547, -1016, -6],[755672, -1016, -6],[-463342, 5731, 6],[-463342, 5731, 6],[]⟩
def Q1 : Co := [-159596, -204]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1414500],[2696980],[1282480],[-1060875],[-1060875],[]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1060875],[2343355],[1282480],[],[-1219014, 6747, 12],[-755672, 1016, 6]⟩
def Q3 : Co := [-159953, -102]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[1414500],[3017600],[1603100],[],[-1282480],[-1282480]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [2706410, 9430]=true := by decide +kernel
def W0 : Co := [755672, -1016, -6]
def W2 : Co := [755672, -1016, -6]
def W3 : Co := [463342, -5731, -6]
def W4 : Co := [597533, 5731, 6]
def W5 : Co := [526808, 1016, 6]
def W8 : Co := [353625]
def W9 : Co := [1060875]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],W4,W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,(plus W2 W5),[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W5,[],W9,[],W3,W4⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],[],[],(plus W8 W9)⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 2 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,w4,w0,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2+w5,0,0⟩ (support c)+
    dot ⟨w5,0,w9,0,w3,w4⟩ (support d)+
    dot ⟨0,0,0,0,0,w8+w9⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 3 c d) (h8 : R 2 c e) (h9 : R 2 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=2706410) (β:=9430) (by decide) affine (f1.hold z.2.1)
end I189

namespace I190
def B : Int := 102
def P : Co := [68, -225, 9]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[36],[69],[69],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[56, 6],[131],[95],[-36],[-36],[]⟩
def Q1 : Co := [-68]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[90],[131],[75, -6],[-56, -6],[-56, -6],[]⟩
def Q2 : Co := [68]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[36],[138],[102],[],[-69],[-33]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[90],[192],[102],[-36],[-131],[-41]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [210, 6]=true := by decide +kernel
def W0 : Co := [33]
def W2 : Co := [75, -6]
def W3 : Co := [36]
def W4 : Co := [62]
def W7 : Co := [20, 6]
def W8 : Co := [34, -6]
def W9 : Co := [7]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],W8,[],W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,(plus W7 W8),[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,w8,0,w2,0,0⟩ (support c)+
    dot ⟨w4+w9,0,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,0,w9,w7+w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=210) (β:=6) (by decide) affine (f1.hold z.2.1)
end I190

namespace I191
def B : Int := 5372
def P : Co := [1956, -3288, 121, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 5 := by decide +kernel
def H0 : Six Co := ⟨[1896],[3634],[3634],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[3342, -247, -3],[6684, -336, -6],[4788, -336, -6],[-1896],[-1896],[]⟩
def Q1 : Co := [13651, 153]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[4740],[8082, -89, -3],[3342, -89, -3],[-3342, 247, 3],[-3342, 247, 3],[]⟩
def Q2 : Co := [-7310, -102]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[1896],[7268],[5372],[],[-3634],[-1738]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[4740],[10112],[5372],[-1896],[-6684, 336, 6],[-3342, 89, 3]⟩
def Q4 : Co := [-6341, -51]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [9480, 316]=true := by decide +kernel
def W0 : Co := [1738]
def W2 : Co := [3342, -89, -3]
def W3 : Co := [1896]
def W4 : Co := [3050, -336, -6]
def W7 : Co := [1446, -247, -3]
def W8 : Co := [1398, 247, 3]
def W9 : Co := [584, 336, 6]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W7,[],(plus W0 W4),[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W8,W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨(plus W4 W9),[],[],[],W3,[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W7,W8⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w7 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z7 : 0≤w7) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨w2,w7,0,w0+w4,0,0⟩ (support b)+
    dot ⟨0,0,w8,w2,0,0⟩ (support c)+
    dot ⟨w4+w9,0,0,0,w3,0⟩ (support d)+
    dot ⟨0,0,0,w9,w7,w8⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 1 a d) (h4 : R 3 b d) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h2 h3 h4 h7 h8 h9
      (val t W0) (val t W2) (val t W3) (val t W4) (val t W7) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W3) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W7) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=9480) (β:=316) (by decide) affine (f2.hold z.2.2.1)
end I191

end Quint05
