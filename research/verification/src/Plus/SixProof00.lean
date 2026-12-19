import Plus.SixPrice
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 200000000
variable {s : Int} {a b c d e f : Box}
set_option maxRecDepth 12000
open Mixed
open Five (ev signCross Co plus per same val vp vz goodVal Avoid cost valid balance)
namespace Case000
def B : Int := 684821250000000000000000000000000000
def P : Co := [53300612700727841365946883031681, -1094115095359630317945069699640968, 50272836129680173344228516508, 1257459310239219439523144, -45864382695730947130, -875367290513336, 7769816988, 213112, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-401164704085346146926181186350054799, 117079693823442100840705553905913, 602427857804277168165444901, -208864726416096495735235, -4102703892856108365, 43898340449579, 1402090487, 7519],[283656545914653853073818813649945201, 117079693823442100840705553905913, 602427857804277168165444901, -208864726416096495735235, -4102703892856108365, 43898340449579, 1402090487, 7519],[684821250000000000000000000000000000],[684821250000000000000000000000000000],[684821250000000000000000000000000000],[283656545914653853073818813649945201, 117079693823442100840705553905913, 602427857804277168165444901, -208864726416096495735235, -4102703892856108365, 43898340449579, 1402090487, 7519]⟩
def Q0 : Co := [-207271977924742991120626530108062879, -23118899905528974128041962796966, -1059661807569001607678527985, -14939372294937430740820, 260993380946703215, 9036272890074, 56535361]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[-183498103216638037438830589336151233, 16469433588974413319136892950071, -1165752595414974939735761333, 9198151157043104568755, 530179582312830045, -1255220164507, -98271271, -527],[501323146783361962561169410663848767, 16469433588974413319136892950071, -1165752595414974939735761333, 9198151157043104568755, 530179582312830045, -1255220164507, -98271271, -527],[684821250000000000000000000000000000],[401164704085346146926181186350054799, -117079693823442100840705553905913, -602427857804277168165444901, 208864726416096495735235, 4102703892856108365, -43898340449579, -1402090487, -7519],[684821250000000000000000000000000000],[501323146783361962561169410663848767, 16469433588974413319136892950071, -1165752595414974939735761333, 9198151157043104568755, 530179582312830045, -1255220164507, -98271271, -527]⟩
def Q1 : Co := [171562554984966305156590338142393248, 23757814216761572808958276003392, 1063130155937505633482356320, 14661401712027895635840, -261631195809778080, -8991882353088, -56257632]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[],[684821250000000000000000000000000000],[684821250000000000000000000000000000],[183498103216638037438830589336151233, -16469433588974413319136892950071, 1165752595414974939735761333, -9198151157043104568755, -530179582312830045, 1255220164507, 98271271, 527],[684821250000000000000000000000000000],[684821250000000000000000000000000000]⟩
def Q2 : Co := [35709422939776685964036191965669631, -638914311232598680916313206426, -3468348368504025803828335, 277970582909535104980, 637814863074865, -44390536986, -277729]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[261571808439567965390310581658398900, 136153518056518860883294875055700, 4099685644049201987372728900, -236459179887225809441500, -5693242639794598500, 47664000943100, 1696904300, 9100],[342410625000000000000000000000000000],[342410625000000000000000000000000000],[],[684821250000000000000000000000000000],[684821250000000000000000000000000000]⟩
def Q3 : Co := [-190559927127251057370658587572410000, 2449401973480664573830904860000, 1244829466338809156821850000, 32480248747931912200000, -282831256130150000, -13235853540000, -82810000]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[684821250000000000000000000000000000],[342410625000000000000000000000000000],[80838816560432034609689418341601100, -136153518056518860883294875055700, -4099685644049201987372728900, 236459179887225809441500, 5693242639794598500, -47664000943100, -1696904300, -9100],[-261571808439567965390310581658398900, -136153518056518860883294875055700, -4099685644049201987372728900, 236459179887225809441500, 5693242639794598500, -47664000943100, -1696904300, -9100],[423249441560432034609689418341601100, -136153518056518860883294875055700, -4099685644049201987372728900, 236459179887225809441500, 5693242639794598500, -47664000943100, -1696904300, -9100],[684821250000000000000000000000000000]⟩
def Q4 : Co := [190559927127251057370658587572410000, -2449401973480664573830904860000, -1244829466338809156821850000, -32480248747931912200000, 282831256130150000, 13235853540000, 82810000]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
def H5 : Six Co := ⟨[684821250000000000000000000000000000],[684821250000000000000000000000000000],[684821250000000000000000000000000000],[],[-342410625000000000000000000000000000],[342410625000000000000000000000000000]⟩
def Q5 : Co := [0]
theorem trial5 : Trial P B (ev H5) := makeTrial (q:=Q5) (by decide +kernel)
theorem affine : same (plus (per H1) (per H3)) [4905990952875000000000000000000000000,68482125000000000000000000000000]=true := by decide +kernel
def W0 : Co := [968477795914653853073818813649945201, 117079693823442100840705553905913, 602427857804277168165444901, -208864726416096495735235, -4102703892856108365, 43898340449579, 1402090487, 7519]
def W2 : Co := [1186144396783361962561169410663848767, 16469433588974413319136892950071, -1165752595414974939735761333, 9198151157043104568755, 530179582312830045, -1255220164507, -98271271, -527]
def W5 : Co := [1027231875000000000000000000000000000]
def W9 : Co := [765660066560432034609689418341601100, -136153518056518860883294875055700, -4099685644049201987372728900, 236459179887225809441500, 5693242639794598500, -47664000943100, -1696904300, -9100]
def W12 : Co := [342410625000000000000000000000000000]
def W13 : Co := [261571808439567965390310581658398900, 136153518056518860883294875055700, 4099685644049201987372728900, -236459179887225809441500, -5693242639794598500, 47664000943100, 1696904300, 9100]
def W14 : Co := [423249441560432034609689418341601100, -136153518056518860883294875055700, -4099685644049201987372728900, 236459179887225809441500, 5693242639794598500, -47664000943100, -1696904300, -9100]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,[],[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W5 W12),[],[],W2,[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,W13,[],W5,[],[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],W14,[],W9,[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
def L5 : Six Co := ⟨[],[],[],W12,(plus W13 W14),[]⟩
theorem valid5 : valid (balance H5 L5)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4) (cost H5 L5)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h12 : R 0 c f) (h13 : R 1 d f) (h14 : R 1 e f)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w9 : Rat) (w12 : Rat) (w13 : Rat) (w14 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z9 : 0≤w9) (z12 : 0≤w12) (z13 : 0≤w13) (z14 : 0≤w14) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2,0,0,w0,0,0⟩ (support b)+
    dot ⟨w5+w12,0,0,w2,0,0⟩ (support c)+
    dot ⟨w9,w13,0,w5,0,0⟩ (support d)+
    dot ⟨0,w14,0,w9,0,0⟩ (support e)+
    dot ⟨0,0,0,w12,w13+w14,0⟩ (support f)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  have r12 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h12) z12
  have r13 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h13) z13
  have r14 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h14) z14
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h12 : R 0 c f) (h13 : R 1 d f) (h14 : R 1 e f) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have f5 := fit g.sixth trial5
  have z := smallSix f0.neg f1.neg f2.neg f3.neg f4.neg f5.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (price g.sixth valid5 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,L5,ev,vz,vp]
    exact pay h0 h2 h5 h9 h12 h13 h14
      (val t W0) (val t W2) (val t W5) (val t W9) (val t W12) (val t W13) (val t W14)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u)
      (goodVal (l:=W12) (by decide +kernel) t u)
      (goodVal (l:=W13) (by decide +kernel) t u)
      (goodVal (l:=W14) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=68482125000000000000000000000000) (α:=4905990952875000000000000000000000000) (by decide) affine ((f1.hold z.2.1).add (f3.hold z.2.2.2.1))
end Case000
namespace Case001
def B : Int := 32052021120000000000000000000000000000
def P : Co := [197004278705243786806629664156078336, -1405468804470569819928758917414124544, -49856283535955708966800545032448, 672316759707931374982702848, 58651242168474591066720, 1148685494293950912, 10514939797872, 46719504, 81]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 11 := by decide +kernel
def H0 : Six Co := ⟨[-18770444644997434446123308697222026112, -37059575506064951946862469742547008, -928279402080515472676406241888, 27551568604228478726520240, 1185063114934842113880, 15129759340443636, 82127048094, 162729],[13281576475002565553876691302777973888, -37059575506064951946862469742547008, -928279402080515472676406241888, 27551568604228478726520240, 1185063114934842113880, 15129759340443636, 82127048094, 162729],[32052021120000000000000000000000000000],[32052021120000000000000000000000000000],[32052021120000000000000000000000000000],[13281576475002565553876691302777973888, -37059575506064951946862469742547008, -928279402080515472676406241888, 27551568604228478726520240, 1185063114934842113880, 15129759340443636, 82127048094, 162729]⟩
def Q0 : Co := [2390583366338586480618826851089008704, -1002111189149236551008711582843712, -14039701201926642635666073360, 881837920199525146734240, 20051607522736617660, 141422776817868, 326922561]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[-8609803444710125230868841173615866368, 153316305515216784673738529206034688, 3108285193653960599582303914368, -118882016289788859593000640, -4583816059955304163680, -57067011479391696, -307577854584, -609444],[23442217675289874769131158826384133632, 153316305515216784673738529206034688, 3108285193653960599582303914368, -118882016289788859593000640, -4583816059955304163680, -57067011479391696, -307577854584, -609444],[32052021120000000000000000000000000000],[18770444644997434446123308697222026112, 37059575506064951946862469742547008, 928279402080515472676406241888, -27551568604228478726520240, -1185063114934842113880, -15129759340443636, -82127048094, -162729],[32052021120000000000000000000000000000],[23442217675289874769131158826384133632, 153316305515216784673738529206034688, 3108285193653960599582303914368, -118882016289788859593000640, -4583816059955304163680, -57067011479391696, -307577854584, -609444]⟩
def Q1 : Co := [-14500138436925243399672990431289721920, -15538386323162537611929853974786240, -73758769620783587809989577200, 13239489311105322240424800, 267271743964051325700, 1842190747087860, 4258534095]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1571533292773672336631279372834157184, 181636241703818078064219189031998656, 3763076682531239157094695318816, -141274985412286003567729680, -5488149993817507553160, -68451043646138652, -369128854458, -731403],[18498079598429958256377052942128044544, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148],[27107883043140083487245894115743910912, -102210870343477856449159019470689792, -2072190129102640399721535942912, 79254677526525906395333760, 3055877373303536109120, 38044674319594464, 205051903056, 406296],[8609803444710125230868841173615866368, -153316305515216784673738529206034688, -3108285193653960599582303914368, 118882016289788859593000640, 4583816059955304163680, 57067011479391696, 307577854584, 609444],[32052021120000000000000000000000000000],[32052021120000000000000000000000000000]⟩
def Q2 : Co := [-2368373490030247978507601516061628480, 21444625346942390517747942822597440, 123298858504175723921927613200, -18319482362361812857648800, -375024392875200416700, -2592317740659660, -5992578945]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[13553941521570041743622947057871955456, -51105435171738928224579509735344896, -1036095064551320199860767971456, 39627338763262953197666880, 1527938686651768054560, 19022337159797232, 102525951528, 203148],[18498079598429958256377052942128044544, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148],[16926546305656285919745773569293887360, -130530806532079149839639679296653760, -2726981617979918957233927347360, 101647646649023050370062800, 3960211307165739498600, 49428706486341420, 266602902930, 528255],[-1571533292773672336631279372834157184, -181636241703818078064219189031998656, -3763076682531239157094695318816, 141274985412286003567729680, 5488149993817507553160, 68451043646138652, 369128854458, 731403],[30480487827226327663368720627165842816, -181636241703818078064219189031998656, -3763076682531239157094695318816, 141274985412286003567729680, 5488149993817507553160, 68451043646138652, 369128854458, 731403],[32052021120000000000000000000000000000]⟩
def Q3 : Co := [14477928560616904897561765096262341696, -4904127834630616354809377264967488, -35500387681465493476271962640, 4198155131056965470489760, 87701041388412473340, 608704216753932, 1407122289]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[32052021120000000000000000000000000000],[18498079598429958256377052942128044544, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148],[4944138076859916512754105884256089088, 102210870343477856449159019470689792, 2072190129102640399721535942912, -79254677526525906395333760, -3055877373303536109120, -38044674319594464, -205051903056, -406296],[-13553941521570041743622947057871955456, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148],[18498079598429958256377052942128044544, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148],[32052021120000000000000000000000000000]⟩
def Q4 : Co := [-4036518356862218973018054526733571072, -5513499170770591387646188519209984, -29266156940903410148551883520, 4707109077101615795719680, 95774450495595981120, 661204507968576, 1528485552]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
def H5 : Six Co := ⟨[32052021120000000000000000000000000000],[32052021120000000000000000000000000000],[32052021120000000000000000000000000000],[8609803444710125230868841173615866368, -153316305515216784673738529206034688, -3108285193653960599582303914368, 118882016289788859593000640, 4583816059955304163680, 57067011479391696, 307577854584, 609444],[-18498079598429958256377052942128044544, -51105435171738928224579509735344896, -1036095064551320199860767971456, 39627338763262953197666880, 1527938686651768054560, 19022337159797232, 102525951528, 203148],[13553941521570041743622947057871955456, -51105435171738928224579509735344896, -1036095064551320199860767971456, 39627338763262953197666880, 1527938686651768054560, 19022337159797232, 102525951528, 203148]⟩
def Q5 : Co := [4036518356862218973018054526733571072, 5513499170770591387646188519209984, 29266156940903410148551883520, -4707109077101615795719680, -95774450495595981120, -661204507968576, -1528485552]
theorem trial5 : Trial P B (ev H5) := makeTrial (q:=Q5) (by decide +kernel)
theorem affine : same (plus (per H1) (per H3)) [231088661870976000000000000000000000000,3205202112000000000000000000000000]=true := by decide +kernel
def W0 : Co := [45333597595002565553876691302777973888, -37059575506064951946862469742547008, -928279402080515472676406241888, 27551568604228478726520240, 1185063114934842113880, 15129759340443636, 82127048094, 162729]
def W2 : Co := [50550100718429958256377052942128044544, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148]
def W5 : Co := [48978567425656285919745773569293887360, -130530806532079149839639679296653760, -2726981617979918957233927347360, 101647646649023050370062800, 3960211307165739498600, 49428706486341420, 266602902930, 528255]
def W9 : Co := [36996159196859916512754105884256089088, 102210870343477856449159019470689792, 2072190129102640399721535942912, -79254677526525906395333760, -3055877373303536109120, -38044674319594464, -205051903056, -406296]
def W11 : Co := [4944138076859916512754105884256089088, 102210870343477856449159019470689792, 2072190129102640399721535942912, -79254677526525906395333760, -3055877373303536109120, -38044674319594464, -205051903056, -406296]
def W12 : Co := [10181336737483797567500120546450023552, 28319936188601293390480659825963968, 654791488877278557512391404448, -22392969122497143974729040, -904333933862203389480, -11384032166746956, -61550999874, -121959]
def W13 : Co := [11982408228796369406991667685037798272, -232741676875557006288798698767343552, -4799171747082559356955463290272, 180902324175548956765396560, 7016088680469275607720, 87473380805935884, 471654805986, 934551]
def W14 : Co := [18498079598429958256377052942128044544, 51105435171738928224579509735344896, 1036095064551320199860767971456, -39627338763262953197666880, -1527938686651768054560, -19022337159797232, -102525951528, -203148]
def L0 : Six Co := ⟨W0,[],[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨(plus W2 W11),[],[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,W12,[],W2,[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨W9,W13,[],W5,[],[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],W14,[],W9,[],[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
def L5 : Six Co := ⟨[],[],[],W11,(plus (plus W12 W13) W14),[]⟩
theorem valid5 : valid (balance H5 L5)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4) (cost H5 L5)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h11 : R 0 b f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 1 e f)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w9 : Rat) (w11 : Rat) (w12 : Rat) (w13 : Rat) (w14 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z9 : 0≤w9) (z11 : 0≤w11) (z12 : 0≤w12) (z13 : 0≤w13) (z14 : 0≤w14) :
    dot ⟨w0,0,0,0,0,0⟩ (support a)+
    dot ⟨w2+w11,0,0,w0,0,0⟩ (support b)+
    dot ⟨w5,w12,0,w2,0,0⟩ (support c)+
    dot ⟨w9,w13,0,w5,0,0⟩ (support d)+
    dot ⟨0,w14,0,w9,0,0⟩ (support e)+
    dot ⟨0,0,0,w11,w12+w13+w14,0⟩ (support f)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  have r11 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h11) z11
  have r12 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h12) z12
  have r13 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h13) z13
  have r14 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h14) z14
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h11 : R 0 b f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 1 e f) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have f5 := fit g.sixth trial5
  have z := smallSix f0.neg f1.neg f2.neg f3.neg f4.neg f5.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (price g.sixth valid5 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,L5,ev,vz,vp]
    exact pay h0 h2 h5 h9 h11 h12 h13 h14
      (val t W0) (val t W2) (val t W5) (val t W9) (val t W11) (val t W12) (val t W13) (val t W14)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u)
      (goodVal (l:=W11) (by decide +kernel) t u)
      (goodVal (l:=W12) (by decide +kernel) t u)
      (goodVal (l:=W13) (by decide +kernel) t u)
      (goodVal (l:=W14) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=3205202112000000000000000000000000) (α:=231088661870976000000000000000000000000) (by decide) affine ((f1.hold z.2.1).add (f3.hold z.2.2.2.1))
end Case001
namespace Case003
def B : Int := 7830900000000
def P : Co := [682296375, -2923738925, 5365, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 13 := by decide +kernel
def H0 : Six Co := ⟨[-4580703010125, -17122050, 495],[2869899369150, -51186740, 2486],[7830900000000],[7830900000000],[7830900000000],[3250196989875, -17122050, 495]⟩
def Q0 : Co := [138647501520, -3719056]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[-1715354357475, -12886390, 121],[2869899369150, -51186740, 2486],[7450602379275, -34064690, 1991],[4580703010125, 17122050, -495],[7830900000000],[6115545642525, -12886390, 121]⟩
def Q1 : Co := [69323750760, -1859528]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1219411713300, 289171520, 4972],[2869899369150, -51186740, 2486],[4585253726625, -38300350, 2365],[1715354357475, 12886390, -121],[7830900000000],[7830900000000]⟩
def Q2 : Co := [-1867075769460, -601612]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[7830900000000],[1331926118400, 84797460, 1356],[112514405100, -204374060, -3616],[-1219411713300, -289171520, -4972],[6611488286700, -289171520, -4972],[7830900000000]⟩
def Q3 : Co := [1187777487600, 11236720]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[7830900000000],[7830900000000],[1650487655850, -340358260, -2486],[-1219411713300, -289171520, -4972],[-1331926118400, -84797460, -1356],[6498973881600, -84797460, -1356]⟩
def Q4 : Co := [1842774323940, 7303868]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
def H5 : Six Co := ⟨[6180412344150, 340358260, 2486],[7830900000000],[7830900000000],[4961000630850, 51186740, -2486],[-2869899369150, 51186740, -2486],[-1650487655850, 340358260, 2486]⟩
def Q5 : Co := [-1371447294360, -12360392]
theorem trial5 : Trial P B (ev H5) := makeTrial (q:=Q5) (by decide +kernel)
theorem affine : same (per H5) [22282825950000,783090000]=true := by decide +kernel
def W0 : Co := [10700799369150, -51186740, 2486]
def W2 : Co := [10700799369150, -51186740, 2486]
def W5 : Co := [7943414405100, -204374060, -3616]
def W8 : Co := [1537973250750, -135984200, 1130]
def W9 : Co := [6611488286700, -289171520, -4972]
def W10 : Co := [380297620725, 34064690, -1991]
def W11 : Co := [2865348652650, 4235660, -374]
def W12 : Co := [2934766070775, 302057910, 4851]
def W14 : Co := [4961000630850, 51186740, -2486]
def L0 : Six Co := ⟨W0,W10,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W11,[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨(plus W5 W8),W12,[],W2,[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,[],W5,[],[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],W14,W8,W9,[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
def L5 : Six Co := ⟨[],[],[],[],(plus (plus W10 W11) W12),W14⟩
theorem valid5 : valid (balance H5 L5)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4) (cost H5 L5)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h14 : R 2 e f)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w8 : Rat) (w9 : Rat) (w10 : Rat) (w11 : Rat) (w12 : Rat) (w14 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z8 : 0≤w8) (z9 : 0≤w9) (z10 : 0≤w10) (z11 : 0≤w11) (z12 : 0≤w12) (z14 : 0≤w14) :
    dot ⟨w0,w10,0,0,0,0⟩ (support a)+
    dot ⟨w2,w11,0,w0,0,0⟩ (support b)+
    dot ⟨w5+w8,w12,0,w2,0,0⟩ (support c)+
    dot ⟨0,w9,0,w5,0,0⟩ (support d)+
    dot ⟨0,0,w14,w8,w9,0⟩ (support e)+
    dot ⟨0,0,0,0,w10+w11+w12,w14⟩ (support f)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r8 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h8) z8
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  have r10 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h10) z10
  have r11 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h11) z11
  have r12 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h12) z12
  have r14 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h14) z14
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h8 : R 0 c e) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h14 : R 2 e f) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have f5 := fit g.sixth trial5
  have z := smallSix f0.neg f1.neg f2.neg f3.neg f4.neg f5.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (price g.sixth valid5 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,L5,ev,vz,vp]
    exact pay h0 h2 h5 h8 h9 h10 h11 h12 h14
      (val t W0) (val t W2) (val t W5) (val t W8) (val t W9) (val t W10) (val t W11) (val t W12) (val t W14)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W8) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u)
      (goodVal (l:=W10) (by decide +kernel) t u)
      (goodVal (l:=W11) (by decide +kernel) t u)
      (goodVal (l:=W12) (by decide +kernel) t u)
      (goodVal (l:=W14) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=783090000) (α:=22282825950000) (by decide) affine (f5.hold z.2.2.2.2.2)
end Case003
namespace Case004
def B : Int := 6120000000000000
def P : Co := [449462781021456, -566438538775392, -957414696, 193512, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 7 := by decide +kernel
def H0 : Six Co := ⟨[-3533435502295392, 65349490608, 1300536, 4],[1639693493113824, 196048471824, 3901608, 12],[6120000000000000],[6120000000000000],[6120000000000000],[2586564497704608, 65349490608, 1300536, 4]⟩
def Q0 : Co := [-2445912522432, -21924288, -48]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[-1120076626721544, 49012117956, 975402, 3],[1639693493113824, 196048471824, 3901608, 12],[5173128995409216, 130698981216, 2601072, 8],[3533435502295392, -65349490608, -1300536, -4],[6120000000000000],[4999923373278456, 49012117956, 975402, 3]⟩
def Q1 : Co := [-1222956261216, -10962144, -24]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[1424016995409216, -73301018784, 2601072, 8],[1639693493113824, 196048471824, 3901608, 12],[2759770119835368, 147036353868, 2926206, 9],[1120076626721544, -49012117956, -975402, -3],[6120000000000000],[6120000000000000]⟩
def Q2 : Co := [1221564609504, 25578336, 56]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[6120000000000000],[1639693493113824, 196048471824, 3901608, 12],[215676497704608, 269349490608, 1300536, 4],[-1424016995409216, 73301018784, -2601072, -8],[4695983004590784, 73301018784, -2601072, -8],[6120000000000000]⟩
def Q3 : Co := [-4890433393152, -58464768, -128]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[6120000000000000],[6120000000000000],[4180076626721544, -49012117956, -975402, -3],[-1939923373278456, -49012117956, -975402, -3],[-1639693493113824, -196048471824, -3901608, -12],[4480306506886176, -196048471824, -3901608, -12]⟩
def Q4 : Co := [3668868783648, 32886432, 72]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
def H5 : Six Co := ⟨[1939923373278456, 49012117956, 975402, 3],[6120000000000000],[6120000000000000],[4480306506886176, -196048471824, -3901608, -12],[-1639693493113824, -196048471824, -3901608, -12],[300229880164632, -147036353868, -2926206, -9]⟩
def Q5 : Co := [3668868783648, 32886432, 72]
theorem trial5 : Trial P B (ev H5) := makeTrial (q:=Q5) (by decide +kernel)
theorem affine : same (per H3) [17367336000000000,612000000000]=true := by decide +kernel
def W0 : Co := [7759693493113824, 196048471824, 3901608, 12]
def W2 : Co := [7759693493113824, 196048471824, 3901608, 12]
def W5 : Co := [6335676497704608, 269349490608, 1300536, 4]
def W9 : Co := [4180076626721544, -49012117956, -975402, -3]
def W10 : Co := [946871004590784, -130698981216, -2601072, -8]
def W11 : Co := [2413358875573848, -16337372652, -325134, -1]
def W12 : Co := [2544093622130760, -122313136740, 1625670, 5]
def W13 : Co := [515906377869240, 122313136740, -1625670, -5]
def W14 : Co := [4480306506886176, -196048471824, -3901608, -12]
def L0 : Six Co := ⟨W0,W10,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W11,[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,W12,[],W2,[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],(plus W9 W13),[],W5,[],[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W14,W9,[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
def L5 : Six Co := ⟨W14,[],[],[],(plus (plus (plus W10 W11) W12) W13),[]⟩
theorem valid5 : valid (balance H5 L5)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4) (cost H5 L5)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 3 e f)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w9 : Rat) (w10 : Rat) (w11 : Rat) (w12 : Rat) (w13 : Rat) (w14 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z9 : 0≤w9) (z10 : 0≤w10) (z11 : 0≤w11) (z12 : 0≤w12) (z13 : 0≤w13) (z14 : 0≤w14) :
    dot ⟨w0,w10,0,0,0,0⟩ (support a)+
    dot ⟨w2,w11,0,w0,0,0⟩ (support b)+
    dot ⟨w5,w12,0,w2,0,0⟩ (support c)+
    dot ⟨0,w9+w13,0,w5,0,0⟩ (support d)+
    dot ⟨0,0,0,w14,w9,0⟩ (support e)+
    dot ⟨w14,0,0,0,w10+w11+w12+w13,0⟩ (support f)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  have r10 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h10) z10
  have r11 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h11) z11
  have r12 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h12) z12
  have r13 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h13) z13
  have r14 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h14) z14
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 1 d f) (h14 : R 3 e f) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have f5 := fit g.sixth trial5
  have z := smallSix f0.neg f1.neg f2.neg f3.neg f4.neg f5.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (price g.sixth valid5 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,L5,ev,vz,vp]
    exact pay h0 h2 h5 h9 h10 h11 h12 h13 h14
      (val t W0) (val t W2) (val t W5) (val t W9) (val t W10) (val t W11) (val t W12) (val t W13) (val t W14)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u)
      (goodVal (l:=W10) (by decide +kernel) t u)
      (goodVal (l:=W11) (by decide +kernel) t u)
      (goodVal (l:=W12) (by decide +kernel) t u)
      (goodVal (l:=W13) (by decide +kernel) t u)
      (goodVal (l:=W14) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=612000000000) (α:=17367336000000000) (by decide) affine (f3.hold z.2.2.2.1)
end Case004
namespace Case005
def B : Int := 40000
def P : Co := [-15344, 56568, 1]
theorem crossP : signCross P=true := by decide +kernel
theorem avoidP : Avoid P 3 := by decide +kernel
def H0 : Six Co := ⟨[-23000],[10000],[40000],[40000],[40000],[17000]⟩
def Q0 : Co := [0]
theorem trial0 : Trial P B (ev H0) := makeTrial (q:=Q0) (by decide +kernel)
def H1 : Six Co := ⟨[-7000],[10000],[33000],[23000],[40000],[33000]⟩
def Q1 : Co := [0]
theorem trial1 : Trial P B (ev H1) := makeTrial (q:=Q1) (by decide +kernel)
def H2 : Six Co := ⟨[10000],[10000],[17000],[7000],[40000],[40000]⟩
def Q2 : Co := [0]
theorem trial2 : Trial P B (ev H2) := makeTrial (q:=Q2) (by decide +kernel)
def H3 : Six Co := ⟨[40000],[11716, -1],[],[-10000],[30000],[40000]⟩
def Q3 : Co := [-1]
theorem trial3 : Trial P B (ev H3) := makeTrial (q:=Q3) (by decide +kernel)
def H4 : Six Co := ⟨[40000],[40000],[28284, 1],[-11716, 1],[-11716, 1],[28284, 1]⟩
def Q4 : Co := [2]
theorem trial4 : Trial P B (ev H4) := makeTrial (q:=Q4) (by decide +kernel)
def H5 : Six Co := ⟨[11716, -1],[40000],[40000],[30000],[-10000],[]⟩
def Q5 : Co := [-1]
theorem trial5 : Trial P B (ev H5) := makeTrial (q:=Q5) (by decide +kernel)
theorem affine : same (per H4) [113136,4]=true := by decide +kernel
def W0 : Co := [50000]
def W2 : Co := [50000]
def W5 : Co := [40000]
def W9 : Co := [28284, 1]
def W10 : Co := [7000]
def W11 : Co := [16000]
def W12 : Co := [17000]
def W13 : Co := [1716, -1]
def W14 : Co := [28284, 1]
def L0 : Six Co := ⟨W0,W10,[],[],[],[]⟩
theorem valid0 : valid (balance H0 L0)=true := by decide +kernel
def L1 : Six Co := ⟨W2,W11,[],W0,[],[]⟩
theorem valid1 : valid (balance H1 L1)=true := by decide +kernel
def L2 : Six Co := ⟨W5,W12,[],W2,[],[]⟩
theorem valid2 : valid (balance H2 L2)=true := by decide +kernel
def L3 : Six Co := ⟨[],W9,W13,W5,[],[]⟩
theorem valid3 : valid (balance H3 L3)=true := by decide +kernel
def L4 : Six Co := ⟨[],[],[],W14,W9,[]⟩
theorem valid4 : valid (balance H4 L4)=true := by decide +kernel
def L5 : Six Co := ⟨W14,[],[],[],(plus (plus W10 W11) W12),W13⟩
theorem valid5 : valid (balance H5 L5)=true := by decide +kernel
theorem bill : same (total (cost H0 L0) (cost H1 L1) (cost H2 L2) (cost H3 L3) (cost H4 L4) (cost H5 L5)) [6*B]=true := by decide +kernel
theorem pay (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 3 e f)
    (w0 : Rat) (w2 : Rat) (w5 : Rat) (w9 : Rat) (w10 : Rat) (w11 : Rat) (w12 : Rat) (w13 : Rat) (w14 : Rat)
    (z0 : 0≤w0) (z2 : 0≤w2) (z5 : 0≤w5) (z9 : 0≤w9) (z10 : 0≤w10) (z11 : 0≤w11) (z12 : 0≤w12) (z13 : 0≤w13) (z14 : 0≤w14) :
    dot ⟨w0,w10,0,0,0,0⟩ (support a)+
    dot ⟨w2,w11,0,w0,0,0⟩ (support b)+
    dot ⟨w5,w12,0,w2,0,0⟩ (support c)+
    dot ⟨0,w9,w13,w5,0,0⟩ (support d)+
    dot ⟨0,0,0,w14,w9,0⟩ (support e)+
    dot ⟨w14,0,0,0,w10+w11+w12,w13⟩ (support f)≤0 := by
  simp only [R] at *
  have r0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h0) z0
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h2) z2
  have r5 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h5) z5
  have r9 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h9) z9
  have r10 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h10) z10
  have r11 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h11) z11
  have r12 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h12) z12
  have r13 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h13) z13
  have r14 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h14) z14
  simp only [dot,support];grind
theorem exclude (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 1 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 1 c f) (h13 : R 2 d f) (h14 : R 3 e f) : False := by
  have f0 := fit g.first trial0
  have f1 := fit g.second trial1
  have f2 := fit g.third trial2
  have f3 := fit g.fourth trial3
  have f4 := fit g.fifth trial4
  have f5 := fit g.sixth trial5
  have z := smallSix f0.neg f1.neg f2.neg f3.neg f4.neg f5.neg (by
    intro t u
    apply paid
      (price g.first valid0 u)
      (price g.second valid1 u)
      (price g.third valid2 u)
      (price g.fourth valid3 u)
      (price g.fifth valid4 u)
      (price g.sixth valid5 u)
      (budget bill t)
    simp only [L0,L1,L2,L3,L4,L5,ev,vz,vp]
    exact pay h0 h2 h5 h9 h10 h11 h12 h13 h14
      (val t W0) (val t W2) (val t W5) (val t W9) (val t W10) (val t W11) (val t W12) (val t W13) (val t W14)
      (goodVal (l:=W0) (by decide +kernel) t u)
      (goodVal (l:=W2) (by decide +kernel) t u)
      (goodVal (l:=W5) (by decide +kernel) t u)
      (goodVal (l:=W9) (by decide +kernel) t u)
      (goodVal (l:=W10) (by decide +kernel) t u)
      (goodVal (l:=W11) (by decide +kernel) t u)
      (goodVal (l:=W12) (by decide +kernel) t u)
      (goodVal (l:=W13) (by decide +kernel) t u)
      (goodVal (l:=W14) (by decide +kernel) t u))
  exact impossible crossP (by decide) avoidP g.pos (β:=4) (α:=113136) (by decide) affine (f4.hold z.2.2.2.2.1)
end Case005
end SixTiles
