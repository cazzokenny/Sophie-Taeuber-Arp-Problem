import Plus.StepPanPrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 40000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
namespace I69
def B : Int := 89030488656000000000000000
def P : Co := [61969055715215466624, -78451810914736748736, 497071396624448416, -627456008964720, -114578355560, 122726172, 38302, 3]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[96172228090647059119638912, 1507837053446725641312256, -3424385088587693957280, -236739233673057920, 690595753127880, 183120164896, 13087218],[96172228090647059119638912, 1507837053446725641312256, -3424385088587693957280, -236739233673057920, 690595753127880, 183120164896, 13087218],[28615295548236947861520576, 21613575222855362682688, -523221631000454611440, 97795973123791840, 108463646182740, 15964829908, 504039],[],[],[]⟩
def Q0 : Co := [-11408665825229770408153640828480, -46531268731371294055876831200, 13585623181863721075688800, 10370754845218977344400, 1403936749311921100, 43129604111610]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[147779138937297407505412224, 1020492481701246852419712, -1934108971724826230560, -223023471197899840, 388088071296760, 111436889992, 8388786],[178060977312000000000000000],[59656163515351296247293888, -510246240850623426209856, 967054485862413115280, 111511735598949920, -194044035648380, -55718444996, -4194393],[-38182607401761407505412224, -975977237373246852419712, 1934108971724826230560, 223023471197899840, -388088071296760, -111436889992, -8388786],[-97838770917112703752706112, -465730996522623426209856, 967054485862413115280, 111511735598949920, -194044035648380, -55718444996, -4194393],[-30281838374702592494587776, 1020492481701246852419712, -1934108971724826230560, -223023471197899840, 388088071296760, 111436889992, 8388786]⟩
def Q1 : Co := [-6924487942109571367887379989120, 29245109181236730056799547200, 1507691602081544515787200, -6085242373748312226400, -1618635173455046600, -117286217589660]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[118404813796648703752706112, 510246240850623426209856, -967054485862413115280, -111511735598949920, 194044035648380, 55718444996, 4194393],[178060977312000000000000000],[89030488656000000000000000],[-8808282261112703752706112, -465730996522623426209856, 967054485862413115280, 111511735598949920, -194044035648380, -55718444996, -4194393],[-97838770917112703752706112, -465730996522623426209856, 967054485862413115280, 111511735598949920, -194044035648380, -55718444996, -4194393],[-59656163515351296247293888, 510246240850623426209856, -967054485862413115280, -111511735598949920, 194044035648380, 55718444996, 4194393]⟩
def Q2 : Co := [-6924487942109571367887379989120, 29245109181236730056799547200, 1507691602081544515787200, -6085242373748312226400, -1618635173455046600, -117286217589660]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[67556932542410111258118336, 1486223478223870278629568, -2901163457587239345840, -334535206796849760, 582132106945140, 167155334988, 12583179],[97838770917112703752706112, 465730996522623426209856, -967054485862413115280, -111511735598949920, 194044035648380, 55718444996, 4194393],[89030488656000000000000000],[],[-28615295548236947861520576, -21613575222855362682688, 523221631000454611440, -97795973123791840, -108463646182740, -15964829908, -504039],[-28615295548236947861520576, -21613575222855362682688, 523221631000454611440, -97795973123791840, -108463646182740, -15964829908, -504039]⟩
def Q3 : Co := [-7153635782016697372235417627520, 102306411757870234723763371200, -8493295497501671227268800, -21908706471398299594400, -4598373146451448600, -276855188245860]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[178060977312000000000000000],[178060977312000000000000000],[30281838374702592494587776, -1020492481701246852419712, 1934108971724826230560, 223023471197899840, -388088071296760, -111436889992, -8388786],[-67556932542410111258118336, -1486223478223870278629568, 2901163457587239345840, 334535206796849760, -582132106945140, -167155334988, -12583179],[-96172228090647059119638912, -1507837053446725641312256, 3424385088587693957280, 236739233673057920, -690595753127880, -183120164896, -13087218],[]⟩
def Q4 : Co := [32411277491465610516163818434240, -114265361388972400781485634400, -8107710888525138879994400, 23708436373675946702800, 6431706744049620700, 468298019313570]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [219193063071072000000000000, 89030488656000000000000]=true := by decide +kernel
def W2 : Co := [80222206394887296247293888, -465730996522623426209856, 967054485862413115280, 111511735598949920, -194044035648380, -55718444996, -4194393]
def W3 : Co := [67556932542410111258118336, 1486223478223870278629568, -2901163457587239345840, -334535206796849760, 582132106945140, 167155334988, 12583179]
def W4 : Co := [29374325140648703752706112, 510246240850623426209856, -967054485862413115280, -111511735598949920, 194044035648380, 55718444996, 4194393]
def W5 : Co := [29374325140648703752706112, 510246240850623426209856, -967054485862413115280, -111511735598949920, 194044035648380, 55718444996, 4194393]
def W6 : Co := [28615295548236947861520576, 21613575222855362682688, -523221631000454611440, 97795973123791840, 108463646182740, 15964829908, 504039]
def W7 : Co := [80222206394887296247293888, -465730996522623426209856, 967054485862413115280, 111511735598949920, -194044035648380, -55718444996, -4194393]
def W9 : Co := [1666542826465644633067200, -1042106056924102215102400, 2457330602725280842000, 125227498074108000, -496551717479500, -127401719900, -8892825]
def L0 : Six Co := ⟨[],W6,W3,[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],[],W2,[],W4,W7⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],[],[],W5,W2⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,(plus W4 W5),[],[],[],W3⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W7,W9,W6,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 0 d e)
    (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w6 : Rat) (w7 : Rat) (w9 : Rat)
    (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z6 : 0≤w6) (z7 : 0≤w7) (z9 : 0≤w9) :
    dot ⟨0,w6,w3,0,0,0⟩ (support a)+
    dot ⟨0,0,w2,0,w4,w7⟩ (support b)+
    dot ⟨0,0,0,0,w5,w2⟩ (support c)+
    dot ⟨w9,w4+w5,0,0,0,w3⟩ (support d)+
    dot ⟨0,0,w7,w9,w6,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r6 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h6) z6
  have r7 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h7) z7
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 4 b d) (h5 : R 4 c d) (h6 : R 1 a e) (h7 : R 5 b e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=219193063071072000000000000) (β:=89030488656000000000000) (by decide) affine (f1.hold z.2.1)
end I69

namespace I70
def B : Int := 30
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[9],[39],[30],[],[],[]⟩
def Q0 : Co := []
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[19, -1],[42],[30],[-9],[-9],[]⟩
def Q1 : Co := [-10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[42],[42],[23, 1],[-19, 1],[-19, 1],[]⟩
def Q2 : Co := [10]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[36],[60],[30],[-12],[-42],[-6]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[60],[60],[24],[-36],[-42],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H2) [69, 3]=true := by decide +kernel
def W0 : Co := [30]
def W2 : Co := [23, 1]
def W4 : Co := [7, -1]
def W5 : Co := [17, 1]
def W8 : Co := [6]
def W9 : Co := [18]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W4,[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],(plus W5 W8),[],W2,[],[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],(plus W4 W5),[]⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W9,W8,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,w4,0,w0,0,0⟩ (support b)+
    dot ⟨0,w5+w8,0,w2,0,0⟩ (support c)+
    dot ⟨w9,0,0,0,w4+w5,0⟩ (support d)+
    dot ⟨0,0,0,w9,w8,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h4 : R 1 b d) (h5 : R 1 c d) (h8 : R 1 c e) (h9 : R 0 d e) : False := by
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
    exact pay h0 h2 h4 h5 h8 h9
      (val t W0) (val t W2) (val t W4) (val t W5) (val t W8) (val t W9)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W4) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (α:=69) (β:=3) (by decide) affine (f2.hold z.2.2.1)
end I70

namespace I71
def B : Int := 210690000
def P : Co := [-48584375, 199392500, 1228350, 2180, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[69498375, -3857400, -11025, -6],[231759000],[210690000],[],[],[]⟩
def Q0 : Co := [-62912250, -538200, -360]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[231759000],[231759000],[162260625, 3857400, 11025, 6],[-69498375, 3857400, 11025, 6],[-69498375, 3857400, 11025, 6],[]⟩
def Q1 : Co := [62912250, 538200, 360]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[259119375, -3857400, -11025, -6],[398165000, -4440900, -14700, -8],[139045625, -583500, -3675, -2],[-92713375, -583500, -3675, -2],[-231759000],[]⟩
def Q2 : Co := [-63436250, 418600, 280]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[259119375, -3857400, -11025, -6],[421380000],[210690000],[-21069000],[-231759000],[-139045625, 583500, 3675, 2]⟩
def Q3 : Co := [524000, -956800, -640]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[421380000],[421380000],[162260625, 3857400, 11025, 6],[-259119375, 3857400, 11025, 6],[-259119375, 3857400, 11025, 6],[]⟩
def Q4 : Co := [62912250, 538200, 360]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (plus (per H1) (per H2)) [958639500, 2106900]=true := by decide +kernel
def W0 : Co := [162260625, 3857400, 11025, 6]
def W2 : Co := [139045625, -583500, -3675, -2]
def W3 : Co := [48429375, -3857400, -11025, -6]
def W4 : Co := [23215000, 4440900, 14700, 8]
def W5 : Co := [166406000, -4440900, -14700, -8]
def W8 : Co := [139045625, -583500, -3675, -2]
def W9 : Co := [23215000, 4440900, 14700, 8]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus W2 W4),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W8,[],W5,[],W2,[]⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,[],[],[],(plus W3 W4),W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],(plus W8 W9),[],[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 0 d e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4,0,w0,0,0⟩ (support b)+
    dot ⟨w8,0,w5,0,w2,0⟩ (support c)+
    dot ⟨w9,0,0,0,w3+w4,w5⟩ (support d)+
    dot ⟨0,0,0,w8+w9,0,0⟩ (support e)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h3) z3
  have r4 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h4) z4
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h8 : R 0 c e) (h9 : R 0 d e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=958639500) (β:=2106900) (by decide) affine ((f1.hold z.2.1).add (f2.hold z.2.2.1))
end I71

namespace I72
def B : Int := 30
def P : Co := [-11, 46, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[10, -1],[33],[30],[],[],[]⟩
def Q0 : Co := [-10]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[33],[33],[23, 1],[-10, 1],[-10, 1],[]⟩
def Q1 : Co := [10]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[50],[60],[20],[-13],[-33],[-10]⟩
def Q2 : Co := []
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[40],[60],[30],[-3],[-33],[-20]⟩
def Q3 : Co := []
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[60],[60],[10],[-23],[-33],[]⟩
def Q4 : Co := []
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
theorem affine : same (per H1) [69, 3]=true := by decide +kernel
def W0 : Co := [23, 1]
def W2 : Co := [10]
def W3 : Co := [7, -1]
def W4 : Co := [3, 1]
def W5 : Co := [27]
def W7 : Co := [10]
def W8 : Co := [27]
def L0 : Six Co := ⟨W0,W3,[],[],[],[]⟩
theorem valid0 : valid (Five.balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨[],(plus (plus W2 W4) W7),[],W0,[],[]⟩
theorem valid1 : valid (Five.balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨[],[],W5,[],W2,W8⟩
theorem valid2 : valid (Five.balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],[],[],[],(plus W3 W4),W5⟩
theorem valid3 : valid (Five.balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W8,[],W7,[]⟩
theorem valid4 : valid (Five.balance H4 L4)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4)) [30*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e)
    (w0 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) (w5 : Rat) (w7 : Rat) (w8 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z3 : 0≤w3) (z4 : 0≤w4) (z5 : 0≤w5) (z7 : 0≤w7) (z8 : 0≤w8) :
    dot ⟨w0,w3,0,0,0,0⟩ (support a)+
    dot ⟨0,w2+w4+w7,0,w0,0,0⟩ (support b)+
    dot ⟨0,0,w5,0,w2,w8⟩ (support c)+
    dot ⟨0,0,0,0,w3+w4,w5⟩ (support d)+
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
theorem exclude (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h5 : R 2 c d) (h7 : R 1 b e) (h8 : R 5 c e) : False := by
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
  exact impossible crossP (by decide) avoidP g.pos (α:=69) (β:=3) (by decide) affine (f1.hold z.2.1)
end I72

end Pan04
