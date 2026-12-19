import FixedTask
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- Enumerate declarations from the imported modules in the kernel
environment. Follow the same dependency relation used by #print axioms,
sharing the visited set across the entire collection. -/
def inspectHexagonAxioms : CoreM Unit := do
  let env ← getEnv
  let mut modules := 0
  let mut count := 0
  let mut thms := 0
  let mut other := 0
  let mut facts : CollectAxioms.State := {}
  let mut rest : CollectAxioms.State := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`ChainColumn,`ChainHorner,`CacheWords,`WordRefinement,`RowRefinement,`CheckRefinement,`AlternateFive,`ReadPacked,`Wide13865,`Wide4553,`Wide14419,`Wide14412,`Wide14410,`Wide14417,`Wide4985,`PartWide00,`Wide4987,`Wide4984,`Wide9707,`Wide4979,`Wide4980,`Wide1763,`Wide4986,`PartWide01,`CutWitnesses,`TwoMethods,`Pilot371,`Pilot469,`Pilot461,`Pilot462,`Pilot443,`Pilot441,`Pilot457,`Pilot259,`Pilot496,`Pilot458,`PartSeven00,`Pilot473,`Pilot497,`Pilot444,`Pilot153,`Pilot1107,`Pilot505,`Pilot151,`Pilot706,`Pilot147,`Pilot440,`PartSeven01,`Pilot504,`Pilot775,`Pilot463,`Pilot1012,`Pilot284,`Pilot704,`Pilot214,`Pilot454,`Pilot260,`Pilot765,`PartSeven02,`Pilot144,`Pilot1010,`Pilot283,`Pilot152,`Pilot258,`Pilot361,`Pilot485,`Pilot736,`Pilot703,`Pilot163,`PartSeven03,`Pilot141,`Pilot471,`Pilot478,`Pilot273,`Pilot149,`Pilot291,`Pilot236,`Pilot700,`Pilot189,`Pilot354,`PartSeven04,`Pilot1103,`Pilot732,`Pilot793,`Pilot844,`Pilot777,`Pilot253,`Pilot705,`Pilot888,`Pilot143,`Pilot282,`PartSeven05,`Pilot1021,`Pilot293,`Pilot229,`Pilot215,`Pilot142,`Pilot242,`Pilot1244,`Pilot239,`Pilot1101,`Pilot205,`PartSeven06,`Pilot439,`Pilot488,`Pilot240,`Pilot174,`Pilot481,`Pilot495,`Pilot735,`Cluster249,`Cluster289,`Cluster483,`PartSeven07,`Cluster164,`Cluster292,`Cluster731,`Cluster1097,`Cluster831,`Cluster176,`Cluster228,`Cluster177,`Cluster1239,`Cluster290,`PartSeven08,`Cluster476,`Cluster246,`Cluster146,`Cluster987,`Cluster917,`Cluster889,`Cluster477,`Cluster921,`Cluster334,`Cluster503,`PartSeven09,`Cluster1092,`Cluster265,`Cluster227,`Cluster893,`Cluster296,`Cluster1241,`Cluster175,`Cluster256,`Cluster231,`Cluster897,`PartSeven10,`Cluster1089,`Cluster965,`Cluster482,`Cluster255,`Cluster916,`Cluster1250,`Cluster968,`Cluster796,`Cluster1248,`Cluster226,`PartSeven11,`Cluster234,`Cluster307,`Cluster1090,`Cluster301,`Cluster896,`Cluster816,`Cluster247,`Cluster306,`Cluster991,`Cluster967,`PartSeven12,`Cluster241,`Cluster270,`Cluster1096,`Cluster1240,`Cluster336,`Cluster305,`Cluster966,`Cluster817,`Cluster1091,`Cluster892,`PartSeven13,`Cluster1242,`Cluster353,`Cluster281,`Cluster245,`Cluster299,`Cluster230,`Cluster920,`Cluster271,`Cluster1238,`Cluster1237,`PartSeven14,`Cluster331,`Cluster329,`Cluster298,`Cluster351,`Cluster333,`Cluster349,`Cluster233,`Cluster894,`Cluster1022,`Cluster244,`PartSeven15,`ClosedRows,`FiveSet000,`FiveSet001,`FiveSet002,`FiveSet003,`FiveSet004,`FiveSet005,`FiveSet006,`FiveSet007,`FiveSet008,`FiveSet009,`FiveSet010,`PartFive00,`FiveSet011,`FiveSet012,`FiveSet013,`FiveSet014,`FiveSet015,`FiveSet016,`FiveSet017,`FiveSet018,`FiveSet019,`FiveSet020,`FiveSet021,`PartFive01,`FiveSet022,`FiveSet023,`FiveSet024,`FiveSet025,`FiveSet026,`FiveSet027,`FiveSet028,`FiveSet029,`FiveSet030,`FiveSet031,`FiveSet032,`PartFive02,`FiveSet033,`FiveSet034,`FiveSet035,`FiveSet036,`FiveSet037,`FiveSet038,`FiveSet039,`FiveSet040,`FiveSet041,`FiveSet042,`FiveSet043,`PartFive03,`FiveSet044,`FiveSet045,`FiveSet046,`FiveSet047,`FiveSet048,`FiveSet049,`FiveSet050,`FiveSet051,`FiveSet052,`FiveSet053,`FiveSet054,`PartFive04,`FiveSet055,`FiveSet056,`FiveSet057,`FiveSet058,`FiveSet059,`FiveSet060,`FiveSet061,`FiveSet062,`FiveSet063,`FiveSet064,`FiveSet065,`PartFive05,`FiveSet066,`FiveSet067,`FiveSet068,`FiveSet069,`FiveSet070,`FiveSet071,`FiveSet072,`FiveSet073,`FiveSet074,`FiveSet075,`FiveSet076,`PartFive06,`FiveSet077,`FiveSet078,`FiveSet079,`FiveSet080,`FiveSet081,`FiveSet082,`FiveSet083,`FiveSet084,`FiveSet085,`FiveSet086,`FiveSet087,`PartFive07,`FiveSet088,`FiveSet089,`FiveSet090,`FiveSet091,`FiveSet092,`FiveSet093,`FiveSet094,`FiveSet095,`FiveSet096,`FiveSet097,`FiveSet098,`PartFive08,`FiveSet099,`FiveSet100,`FiveSet101,`FiveSet102,`FiveSet103,`FiveSet104,`FiveSet105,`FiveSet106,`FiveSet107,`FiveSet108,`FiveSet109,`PartFive09,`AddedRows,`Hot10036,`Hot9838,`Hot9916,`Hot9924,`Hot10940,`Hot9915,`Hot10052,`Hot9872,`Hot10930,`Hot9864,`Hot10038,`PartHot00,`Hot10037,`Hot9840,`Hot9839,`Hot10092,`Hot10091,`Hot10987,`Hot9973,`Hot11011,`Hot10026,`Hot10911,`Hot9823,`PartHot01,`Hot9826,`Hot10933,`Hot9894,`Hot11021,`Hot10055,`Hot10054,`Hot9867,`Hot9866,`Hot11013,`Hot10030,`Hot10059,`PartHot02,`Hot10914,`Hot9832,`Hot10028,`Hot9874,`Hot10931,`Hot10027,`Hot9825,`Hot9830,`Hot9829,`Hot10912,`Hot9901,`PartHot03,`Hot10074,`Hot11027,`Hot10043,`Hot10042,`Hot9856,`Hot9824,`Hot11014,`Hot9855,`Hot10079,`Hot10032,`Hot10921,`PartHot04,`Hot9834,`Hot10934,`Hot9895,`Hot10936,`Hot9900,`Hot10053,`Hot10068,`Hot11025,`Hot9865,`Hot11486,`Hot9896,`PartHot05,`Hot11478,`Hot10704,`Hot10705,`Hot10583,`Hot10584,`Hot10109,`Hot11045,`Hot11480,`Hot10075,`Hot10069,`Hot10758,`PartHot06,`FrequentRows,`SixSet000,`SixSet001,`SixSet002,`SixSet003,`SixSet004,`SixSet005,`SixSet006,`SixSet007,`SixSet008,`SixSet009,`PartSix00,`SixSet010,`SixSet011,`SixSet012,`SixSet013,`SixSet014,`SixSet015,`SixSet016,`SixSet017,`SixSet018,`SixSet019,`PartSix01,`SixSet020,`SixSet100,`SixSet101,`SixSet102,`SixSet103,`SixSet104,`SixSet105,`SixSet106,`SixSet107,`SixSet108,`PartSix02,`SixSet109,`SixSet110,`SixSet111,`SixSet112,`SixSet200,`SixSet201,`SixSet202,`SixSet203,`SixSet204,`SixSet205,`PartSix03,`SixSet206,`SixSet207,`SixSet208,`SixSet209,`SixSet210,`SixSet211,`SixSet212,`SixSet213,`SixSet214,`SixSet215,`PartSix04,`SixSet216,`SixSet217,`SixSet218,`SixSet219,`SixSet220,`SixSet221,`SixSet222,`SixSet223,`SixSet224,`SixSet225,`PartSix05,`SixSet300,`SixSet301,`SixSet302,`SixSet303,`SixSet304,`SixSet305,`SixSet306,`SixSet307,`SixSet308,`SixSet309,`PartSix06,`SixSet310,`SixSet311,`SixSet312,`SixSet400,`SixSet401,`SixSet500,`SixSet501,`SixSet502,`SixSet503,`SixSet504,`PartSix07,`SixSet505,`SixSet506,`SixSet507,`PartSix08,`SixRows,`LateEight,`EightRows,`BatchRows,`DropWitness,`LatestRows,`OpenEight,`Remaining8,`SevenFixed,`ExactDomain,`FixedTask].contains name then
      modules := modules+1
      let mut localCount := 0
      for decl in data.constNames do
        let some ci := env.checked.get.find? decl | throwError "Missing kernel declaration {decl}"
        count := count+1
        if ci matches .thmInfo _ then
          thms := thms+1
          localCount := localCount+1
          facts := ((CollectAxioms.collect decl).run env |>.run facts).2
        else
          other := other+1
          rest := ((CollectAxioms.collect decl).run env |>.run rest).2
      IO.println s!"{name} {data.constNames.size} {localCount}"
  IO.println s!"Supplementary modules {modules}"
  IO.println s!"Declarations {count}, theorem entries {thms}, other entries {other}"
  IO.println s!"Theorem dependencies {facts.axioms}"
  IO.println s!"Other dependencies {rest.axioms}"
  unless modules == 512 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (#[`ChainColumn,`ChainHorner,`CacheWords,`WordRefinement,`RowRefinement,`CheckRefinement,`AlternateFive,`ReadPacked,`Wide13865,`Wide4553,`Wide14419,`Wide14412,`Wide14410,`Wide14417,`Wide4985,`PartWide00,`Wide4987,`Wide4984,`Wide9707,`Wide4979,`Wide4980,`Wide1763,`Wide4986,`PartWide01,`CutWitnesses,`TwoMethods,`Pilot371,`Pilot469,`Pilot461,`Pilot462,`Pilot443,`Pilot441,`Pilot457,`Pilot259,`Pilot496,`Pilot458,`PartSeven00,`Pilot473,`Pilot497,`Pilot444,`Pilot153,`Pilot1107,`Pilot505,`Pilot151,`Pilot706,`Pilot147,`Pilot440,`PartSeven01,`Pilot504,`Pilot775,`Pilot463,`Pilot1012,`Pilot284,`Pilot704,`Pilot214,`Pilot454,`Pilot260,`Pilot765,`PartSeven02,`Pilot144,`Pilot1010,`Pilot283,`Pilot152,`Pilot258,`Pilot361,`Pilot485,`Pilot736,`Pilot703,`Pilot163,`PartSeven03,`Pilot141,`Pilot471,`Pilot478,`Pilot273,`Pilot149,`Pilot291,`Pilot236,`Pilot700,`Pilot189,`Pilot354,`PartSeven04,`Pilot1103,`Pilot732,`Pilot793,`Pilot844,`Pilot777,`Pilot253,`Pilot705,`Pilot888,`Pilot143,`Pilot282,`PartSeven05,`Pilot1021,`Pilot293,`Pilot229,`Pilot215,`Pilot142,`Pilot242,`Pilot1244,`Pilot239,`Pilot1101,`Pilot205,`PartSeven06,`Pilot439,`Pilot488,`Pilot240,`Pilot174,`Pilot481,`Pilot495,`Pilot735,`Cluster249,`Cluster289,`Cluster483,`PartSeven07,`Cluster164,`Cluster292,`Cluster731,`Cluster1097,`Cluster831,`Cluster176,`Cluster228,`Cluster177,`Cluster1239,`Cluster290,`PartSeven08,`Cluster476,`Cluster246,`Cluster146,`Cluster987,`Cluster917,`Cluster889,`Cluster477,`Cluster921,`Cluster334,`Cluster503,`PartSeven09,`Cluster1092,`Cluster265,`Cluster227,`Cluster893,`Cluster296,`Cluster1241,`Cluster175,`Cluster256,`Cluster231,`Cluster897,`PartSeven10,`Cluster1089,`Cluster965,`Cluster482,`Cluster255,`Cluster916,`Cluster1250,`Cluster968,`Cluster796,`Cluster1248,`Cluster226,`PartSeven11,`Cluster234,`Cluster307,`Cluster1090,`Cluster301,`Cluster896,`Cluster816,`Cluster247,`Cluster306,`Cluster991,`Cluster967,`PartSeven12,`Cluster241,`Cluster270,`Cluster1096,`Cluster1240,`Cluster336,`Cluster305,`Cluster966,`Cluster817,`Cluster1091,`Cluster892,`PartSeven13,`Cluster1242,`Cluster353,`Cluster281,`Cluster245,`Cluster299,`Cluster230,`Cluster920,`Cluster271,`Cluster1238,`Cluster1237,`PartSeven14,`Cluster331,`Cluster329,`Cluster298,`Cluster351,`Cluster333,`Cluster349,`Cluster233,`Cluster894,`Cluster1022,`Cluster244,`PartSeven15,`ClosedRows,`FiveSet000,`FiveSet001,`FiveSet002,`FiveSet003,`FiveSet004,`FiveSet005,`FiveSet006,`FiveSet007,`FiveSet008,`FiveSet009,`FiveSet010,`PartFive00,`FiveSet011,`FiveSet012,`FiveSet013,`FiveSet014,`FiveSet015,`FiveSet016,`FiveSet017,`FiveSet018,`FiveSet019,`FiveSet020,`FiveSet021,`PartFive01,`FiveSet022,`FiveSet023,`FiveSet024,`FiveSet025,`FiveSet026,`FiveSet027,`FiveSet028,`FiveSet029,`FiveSet030,`FiveSet031,`FiveSet032,`PartFive02,`FiveSet033,`FiveSet034,`FiveSet035,`FiveSet036,`FiveSet037,`FiveSet038,`FiveSet039,`FiveSet040,`FiveSet041,`FiveSet042,`FiveSet043,`PartFive03,`FiveSet044,`FiveSet045,`FiveSet046,`FiveSet047,`FiveSet048,`FiveSet049,`FiveSet050,`FiveSet051,`FiveSet052,`FiveSet053,`FiveSet054,`PartFive04,`FiveSet055,`FiveSet056,`FiveSet057,`FiveSet058,`FiveSet059,`FiveSet060,`FiveSet061,`FiveSet062,`FiveSet063,`FiveSet064,`FiveSet065,`PartFive05,`FiveSet066,`FiveSet067,`FiveSet068,`FiveSet069,`FiveSet070,`FiveSet071,`FiveSet072,`FiveSet073,`FiveSet074,`FiveSet075,`FiveSet076,`PartFive06,`FiveSet077,`FiveSet078,`FiveSet079,`FiveSet080,`FiveSet081,`FiveSet082,`FiveSet083,`FiveSet084,`FiveSet085,`FiveSet086,`FiveSet087,`PartFive07,`FiveSet088,`FiveSet089,`FiveSet090,`FiveSet091,`FiveSet092,`FiveSet093,`FiveSet094,`FiveSet095,`FiveSet096,`FiveSet097,`FiveSet098,`PartFive08,`FiveSet099,`FiveSet100,`FiveSet101,`FiveSet102,`FiveSet103,`FiveSet104,`FiveSet105,`FiveSet106,`FiveSet107,`FiveSet108,`FiveSet109,`PartFive09,`AddedRows,`Hot10036,`Hot9838,`Hot9916,`Hot9924,`Hot10940,`Hot9915,`Hot10052,`Hot9872,`Hot10930,`Hot9864,`Hot10038,`PartHot00,`Hot10037,`Hot9840,`Hot9839,`Hot10092,`Hot10091,`Hot10987,`Hot9973,`Hot11011,`Hot10026,`Hot10911,`Hot9823,`PartHot01,`Hot9826,`Hot10933,`Hot9894,`Hot11021,`Hot10055,`Hot10054,`Hot9867,`Hot9866,`Hot11013,`Hot10030,`Hot10059,`PartHot02,`Hot10914,`Hot9832,`Hot10028,`Hot9874,`Hot10931,`Hot10027,`Hot9825,`Hot9830,`Hot9829,`Hot10912,`Hot9901,`PartHot03,`Hot10074,`Hot11027,`Hot10043,`Hot10042,`Hot9856,`Hot9824,`Hot11014,`Hot9855,`Hot10079,`Hot10032,`Hot10921,`PartHot04,`Hot9834,`Hot10934,`Hot9895,`Hot10936,`Hot9900,`Hot10053,`Hot10068,`Hot11025,`Hot9865,`Hot11486,`Hot9896,`PartHot05,`Hot11478,`Hot10704,`Hot10705,`Hot10583,`Hot10584,`Hot10109,`Hot11045,`Hot11480,`Hot10075,`Hot10069,`Hot10758,`PartHot06,`FrequentRows,`SixSet000,`SixSet001,`SixSet002,`SixSet003,`SixSet004,`SixSet005,`SixSet006,`SixSet007,`SixSet008,`SixSet009,`PartSix00,`SixSet010,`SixSet011,`SixSet012,`SixSet013,`SixSet014,`SixSet015,`SixSet016,`SixSet017,`SixSet018,`SixSet019,`PartSix01,`SixSet020,`SixSet100,`SixSet101,`SixSet102,`SixSet103,`SixSet104,`SixSet105,`SixSet106,`SixSet107,`SixSet108,`PartSix02,`SixSet109,`SixSet110,`SixSet111,`SixSet112,`SixSet200,`SixSet201,`SixSet202,`SixSet203,`SixSet204,`SixSet205,`PartSix03,`SixSet206,`SixSet207,`SixSet208,`SixSet209,`SixSet210,`SixSet211,`SixSet212,`SixSet213,`SixSet214,`SixSet215,`PartSix04,`SixSet216,`SixSet217,`SixSet218,`SixSet219,`SixSet220,`SixSet221,`SixSet222,`SixSet223,`SixSet224,`SixSet225,`PartSix05,`SixSet300,`SixSet301,`SixSet302,`SixSet303,`SixSet304,`SixSet305,`SixSet306,`SixSet307,`SixSet308,`SixSet309,`PartSix06,`SixSet310,`SixSet311,`SixSet312,`SixSet400,`SixSet401,`SixSet500,`SixSet501,`SixSet502,`SixSet503,`SixSet504,`PartSix07,`SixSet505,`SixSet506,`SixSet507,`PartSix08,`SixRows,`LateEight,`EightRows,`BatchRows,`DropWitness,`LatestRows,`OpenEight,`Remaining8,`SevenFixed,`ExactDomain,`FixedTask] ++ #[`DigitBound,`ColumnWord,`CachedRows,`PackedHorner,`Subsystem,`Substitute,`Pattern3x000,`WorkedTriple,`FillRows,`Archive,`KeySet,`Case00011,`Case00012,`Case00013,`Case00014,`Case00120,`Case01588,`Case01589,`Case04193,`Case04915,`Case05004,`Case05029,`Case05229,`Case05475,`Case05550,`Case05751,`Case08775,`Case08865,`Case09136,`Case09410,`Case09417,`Case09418,`Case09708,`StrictEntries,`UnaryEntries,`Squares,`SquareSet00,`LedgerA00,`SquareSet01,`LedgerA01,`SquareSet02,`LedgerA02,`SquareSet03,`SquareSet04,`SquareSet05,`SquareSet06,`LedgerA03,`LedgerA04,`Pattern3x001,`Pattern3x002,`Pattern4x000,`LedgerA05,`Pattern4x001,`Pattern4x002,`LedgerA06,`Pattern4x003,`Pattern4x004,`LedgerA07,`Pattern4x005,`Pattern4x006,`LedgerA08,`Pattern4x007,`Pattern4x008,`LedgerA09,`Pattern4x009,`Pattern4x010,`LedgerA10,`Pattern4x011,`Pattern4x012,`LedgerA11,`Pattern4x013,`Pattern4x014,`Pattern4x015,`LedgerA12,`Pattern4x016,`Pattern4x017,`Pattern4x018,`Pattern4x019,`LedgerA13,`Pattern4x020,`Pattern4x021,`Pattern4x022,`Pattern4x023,`Pattern4x024,`Pattern4x025,`Pattern4x026,`Pattern4x027,`Pattern4x028,`Pattern4x029,`LedgerA14,`Pattern4x030,`Pattern4x031,`Pattern4x032,`Pattern4x033,`Pattern4x034,`Pattern4x035,`Pattern4x036,`Pattern4x037,`Pattern4x038,`Pattern4x039,`Pattern4x040,`Pattern4x041,`Pattern4x042,`Pattern4x043,`Pattern4x044,`Pattern4x045,`Pattern4x046,`Pattern4x047,`Pattern4x048,`Pattern4x049,`Pattern4x050,`Pattern4x051,`LedgerA15,`Pattern4x052,`Pattern4x053,`Pattern4x054,`LedgerA16,`SmallSystems,`Pattern5x875,`Pattern5x885,`Pattern5x884,`Pattern5x897,`Pattern5x872,`Pattern5x879,`Pattern5x876,`Pattern5x878,`Pattern5x846,`Pattern5x886,`Pattern5x631,`Pattern5x882,`Pattern5x891,`Pattern5x873,`Pattern5x887,`Pattern5x845,`Pattern5x896,`Pattern5x877,`Pattern5x892,`Pattern5x859,`Pattern5x802,`Pattern5x856,`LedgerB00,`Pattern5x569,`Pattern5x646,`Pattern5x575,`Pattern5x857,`Pattern5x858,`Pattern5x559,`Pattern5x871,`Pattern5x551,`Pattern5x552,`Pattern5x571,`Pattern5x642,`Pattern5x795,`Pattern5x801,`Pattern5x587,`Pattern5x527,`Pattern5x779,`Pattern5x798,`Pattern5x810,`Pattern5x576,`Pattern5x360,`Pattern5x865,`Pattern5x790,`LedgerB01,`Pattern5x869,`Pattern5x888,`Pattern5x342,`Pattern5x812,`Pattern5x553,`Pattern5x358,`Pattern5x539,`Pattern5x881,`Pattern5x395,`Pattern5x893,`Pattern5x367,`Pattern5x380,`Pattern5x545,`Pattern5x811,`Pattern5x451,`Pattern5x369,`Pattern5x889,`Pattern5x822,`Pattern5x347,`Pattern5x808,`Pattern5x537,`Pattern5x582,`LedgerB02,`Pattern5x577,`Pattern5x336,`Pattern5x820,`Pattern5x334,`Pattern5x528,`Pattern5x448,`Pattern5x437,`Pattern5x643,`Pattern5x578,`Pattern5x789,`Pattern5x572,`Pattern5x426,`Pattern5x332,`Pattern5x529,`Pattern5x791,`Pattern5x781,`Pattern5x601,`Pattern5x640,`Pattern5x409,`Pattern5x855,`Pattern5x431,`Pattern5x785,`LedgerB03,`Pattern5x401,`Pattern5x524,`Pattern5x819,`Pattern5x424,`Pattern5x446,`Pattern5x441,`Pattern5x548,`Pattern5x641,`Pattern5x411,`Pattern5x591,`Pattern5x364,`Pattern5x370,`Pattern5x792,`Pattern5x854,`Pattern5x433,`Pattern5x848,`Pattern5x579,`Pattern5x777,`Pattern5x567,`Pattern5x541,`Pattern5x349,`Pattern5x429,`LedgerB04,`Pattern5x536,`Pattern5x778,`Pattern5x449,`Pattern5x439,`Pattern5x566,`Pattern5x435,`Pattern5x605,`Pattern5x813,`Pattern5x868,`Pattern5x814,`Pattern5x796,`Pattern5x407,`Pattern5x637,`Pattern5x806,`Pattern5x647,`Pattern5x416,`Pattern5x405,`Pattern5x596,`Pattern5x589,`Pattern5x350,`Pattern5x530,`Pattern5x404,`LedgerB05,`Pattern5x780,`Pattern5x860,`Pattern5x434,`Pattern5x598,`Pattern5x428,`Pattern5x389,`Pattern5x354,`Pattern5x805,`Pattern5x883,`Pattern5x634,`Pattern5x590,`Pattern5x574,`Pattern5x639,`Pattern5x584,`Pattern5x344,`Pattern5x556,`Pattern5x420,`Pattern5x593,`Pattern5x773,`Pattern5x402,`Pattern5x368,`Pattern5x445,`LedgerB06,`Pattern5x382,`Pattern5x375,`Pattern5x864,`Pattern5x355,`Pattern5x538,`Pattern5x391,`Pattern5x383,`Pattern5x592,`Pattern5x638,`Pattern5x635,`Pattern5x339,`Pattern5x644,`Pattern5x809,`Pattern5x555,`Pattern5x345,`Pattern5x815,`Pattern5x851,`Pattern5x867,`Pattern5x452,`Pattern5x561,`Pattern5x547,`Pattern5x636,`LedgerB07,`Pattern5x776,`Pattern5x379,`Pattern5x565,`Pattern5x385,`Pattern5x568,`Pattern5x408,`Pattern5x357,`Pattern5x549,`Pattern5x583,`Pattern5x415,`Pattern5x794,`Pattern5x554,`Pattern5x531,`Pattern5x353,`Pattern5x546,`Pattern5x365,`Pattern5x816,`Pattern5x521,`Pattern5x341,`Pattern5x377,`Pattern5x606,`Pattern5x786,`LedgerB08,`Pattern5x580,`Pattern5x522,`Pattern5x436,`Pattern5x849,`Pattern5x853,`Pattern5x585,`Pattern5x870,`Pattern5x526,`Pattern5x558,`Pattern5x362,`Pattern5x535,`Pattern5x392,`Pattern5x562,`Pattern5x444,`Pattern5x774,`Pattern5x338,`Pattern5x430,`Pattern5x372,`Pattern5x610,`Pattern5x386,`Pattern5x563,`Pattern5x443,`LedgerB09,`Pattern5x340,`Pattern5x440,`Pattern5x880,`Pattern5x418,`Pattern5x597,`Pattern5x356,`Pattern5x570,`Pattern5x442,`Pattern5x821,`Pattern5x784,`Pattern5x890,`Pattern5x343,`Pattern5x374,`Pattern5x373,`Pattern5x852,`Pattern5x412,`Pattern5x363,`Pattern5x632,`Pattern5x371,`Pattern5x399,`Pattern5x604,`Pattern5x413,`LedgerB10,`Pattern5x611,`Pattern5x800,`Pattern5x534,`Pattern5x406,`Pattern5x612,`Pattern5x581,`Pattern5x803,`Pattern5x797,`Pattern5x523,`Pattern5x603,`Pattern5x599,`Pattern5x387,`Pattern5x335,`Pattern5x557,`Pattern5x894,`Pattern5x400,`Pattern5x817,`Pattern5x633,`Pattern5x850,`Pattern5x595,`Pattern5x422,`Pattern5x417,`LedgerB11,`Pattern5x608,`Pattern5x398,`Pattern5x333,`Pattern5x607,`Pattern5x863,`Pattern5x818,`Pattern5x550,`Pattern5x560,`Pattern5x384,`Pattern5x861,`Pattern5x594,`Pattern5x346,`Pattern5x427,`Pattern5x542,`Pattern5x586,`Pattern5x648,`Pattern5x862,`Pattern5x419,`Pattern5x630,`Pattern5x588,`Pattern5x782,`Pattern5x394,`LedgerB12,`Pattern5x393,`Pattern5x540,`Pattern5x421,`Pattern5x775,`Pattern5x866,`Pattern5x396,`Pattern5x532,`Pattern5x397,`Pattern5x337,`Pattern5x376,`Pattern5x804,`Pattern5x823,`Pattern5x378,`Pattern5x381,`Pattern5x609,`Pattern5x366,`Pattern5x359,`Pattern5x787,`Pattern5x543,`Pattern5x645,`Pattern5x432,`Pattern5x520,`LedgerB13,`Pattern5x895,`Pattern5x799,`Pattern5x438,`Pattern5x600,`Pattern5x807,`Pattern5x564,`Pattern5x450,`Pattern5x602,`Pattern5x793,`Pattern5x425,`Pattern5x447,`Pattern5x352,`Pattern5x544,`Pattern5x533,`Pattern5x525,`Pattern5x351,`Pattern5x874,`Pattern5x847,`Pattern5x361,`Pattern5x423,`Pattern5x788,`Pattern5x403,`LedgerB14,`Pattern5x783,`Pattern5x573,`Pattern5x390,`Pattern5x348,`Pattern5x414,`Pattern5x388,`Pattern5x410,`LedgerB15,`FiveSeven,`Pattern5x085,`Pattern5x062,`Pattern5x735,`Pattern5x056,`Pattern5x075,`Pattern5x206,`Pattern5x070,`Pattern5x165,`Pattern5x166,`Pattern5x142,`Pattern5x742,`Pattern5x495,`Pattern5x037,`Pattern5x017,`Pattern5x229,`Pattern5x042,`Pattern5x038,`Pattern5x243,`Pattern5x049,`Pattern5x322,`Pattern5x152,`Pattern5x104,`LedgerC00,`Pattern5x088,`Pattern5x120,`Pattern5x151,`Pattern5x191,`Pattern5x326,`Pattern5x116,`Pattern5x295,`Pattern5x097,`Pattern5x746,`Pattern5x216,`Pattern5x138,`Pattern5x177,`Pattern5x014,`Pattern5x000,`Pattern5x052,`Pattern5x040,`Pattern5x051,`Pattern5x274,`Pattern5x469,`Pattern5x197,`Pattern5x128,`Pattern5x023,`LedgerC01,`Pattern5x078,`Pattern5x487,`Pattern5x154,`Pattern5x048,`Pattern5x331,`Pattern5x148,`Pattern5x679,`Pattern5x199,`Pattern5x161,`Pattern5x107,`Pattern5x269,`Pattern5x275,`Pattern5x225,`Pattern5x071,`Pattern5x315,`Pattern5x483,`Pattern5x499,`Pattern5x297,`Pattern5x303,`Pattern5x092,`Pattern5x237,`Pattern5x321,`LedgerC02,`Pattern5x170,`Pattern5x309,`Pattern5x009,`Pattern5x035,`Pattern5x022,`Pattern5x494,`Pattern5x235,`Pattern5x268,`Pattern5x238,`Pattern5x089,`Pattern5x100,`Pattern5x036,`Pattern5x106,`Pattern5x504,`Pattern5x480,`Pattern5x059,`Pattern5x044,`Pattern5x156,`Pattern5x130,`Pattern5x207,`Pattern5x227,`Pattern5x187,`LedgerC03,`Pattern5x080,`Pattern5x325,`Pattern5x242,`Pattern5x293,`Pattern5x486,`Pattern5x101,`Pattern5x084,`Pattern5x033,`Pattern5x313,`Pattern5x245,`Pattern5x300,`Pattern5x329,`Pattern5x684,`Pattern5x175,`Pattern5x068,`Pattern5x041,`Pattern5x463,`Pattern5x122,`Pattern5x289,`Pattern5x112,`Pattern5x114,`Pattern5x025,`LedgerC04,`Pattern5x063,`Pattern5x183,`Pattern5x252,`Pattern5x099,`Pattern5x205,`Pattern5x050,`Pattern5x047,`Pattern5x143,`Pattern5x195,`Pattern5x026,`Pattern5x153,`Pattern5x103,`Pattern5x167,`Pattern5x030,`Pattern5x144,`Pattern5x039,`Pattern5x500,`Pattern5x505,`Pattern5x096,`Pattern5x674,`Pattern5x011,`Pattern5x240,`LedgerC05,`Pattern5x188,`Pattern5x113,`Pattern5x155,`Pattern5x010,`Pattern5x021,`Pattern5x200,`Pattern5x178,`Pattern5x267,`Pattern5x307,`Pattern5x082,`Pattern5x475,`Pattern5x149,`Pattern5x001,`Pattern5x474,`Pattern5x201,`Pattern5x168,`Pattern5x163,`Pattern5x110,`Pattern5x176,`Pattern5x124,`Pattern5x147,`Pattern5x007,`LedgerC06,`Pattern5x173,`Pattern5x087,`Pattern5x272,`Pattern5x291,`Pattern5x306,`Pattern5x108,`Pattern5x133,`Pattern5x253,`Pattern5x255,`Pattern5x209,`Pattern5x294,`Pattern5x519,`Pattern5x221,`Pattern5x492,`Pattern5x189,`Pattern5x260,`Pattern5x127,`Pattern5x517,`Pattern5x473,`Pattern5x069,`Pattern5x467,`Pattern5x002,`LedgerC07,`Pattern5x282,`Pattern5x072,`Pattern5x479,`Pattern5x254,`Pattern5x171,`Pattern5x019,`Pattern5x117,`Pattern5x005,`Pattern5x174,`Pattern5x182,`Pattern5x135,`Pattern5x150,`Pattern5x046,`Pattern5x076,`Pattern5x086,`Pattern5x476,`Pattern5x180,`Pattern5x290,`Pattern5x027,`Pattern5x222,`Pattern5x102,`Pattern5x721,`LedgerC08,`Pattern5x518,`Pattern5x134,`Pattern5x137,`Pattern5x208,`Pattern5x506,`Pattern5x460,`Pattern5x186,`Pattern5x020,`Pattern5x145,`Pattern5x179,`Pattern5x140,`Pattern5x286,`Pattern5x318,`Pattern5x119,`Pattern5x016,`Pattern5x172,`Pattern5x121,`Pattern5x125,`Pattern5x512,`Pattern5x029,`Pattern5x095,`Pattern5x060,`LedgerC09,`Pattern5x213,`Pattern5x157,`Pattern5x159,`Pattern5x024,`Pattern5x283,`Pattern5x115,`Pattern5x057,`Pattern5x308,`Pattern5x105,`Pattern5x292,`Pattern5x219,`Pattern5x141,`Pattern5x053,`Pattern5x034,`Pattern5x210,`Pattern5x244,`Pattern5x489,`Pattern5x132,`Pattern5x067,`Pattern5x468,`Pattern5x323,`Pattern5x265,`LedgerC10,`Pattern5x093,`Pattern5x065,`Pattern5x061,`Pattern5x181,`Pattern5x006,`Pattern5x136,`Pattern5x169,`Pattern5x083,`Pattern5x270,`Pattern5x249,`Pattern5x763,`Pattern5x324,`Pattern5x314,`Pattern5x004,`Pattern5x129,`Pattern5x074,`Pattern5x073,`Pattern5x094,`Pattern5x160,`Pattern5x109,`Pattern5x228,`Pattern5x212,`LedgerC11,`Pattern5x311,`Pattern5x224,`Pattern5x098,`Pattern5x218,`Pattern5x287,`Pattern5x768,`Pattern5x064,`Pattern5x477,`Pattern5x198,`Pattern5x077,`Pattern5x012,`Pattern5x031,`Pattern5x015,`Pattern5x211,`Pattern5x496,`Pattern5x139,`Pattern5x675,`Pattern5x045,`Pattern5x185,`Pattern5x090,`Pattern5x081,`Pattern5x736,`LedgerC12,`Pattern5x717,`Pattern5x266,`Pattern5x018,`Pattern5x259,`Pattern5x162,`Pattern5x223,`Pattern5x220,`Pattern5x184,`Pattern5x028,`Pattern5x158,`Pattern5x651,`Pattern5x327,`Pattern5x271,`Pattern5x032,`Pattern5x164,`Pattern5x066,`Pattern5x258,`Pattern5x146,`Pattern5x503,`Pattern5x008,`Pattern5x281,`Pattern5x003,`LedgerC13,`Pattern5x277,`Pattern5x111,`Pattern5x493,`Pattern5x239,`Pattern5x013,`Pattern5x485,`Pattern5x285,`Pattern5x490,`Pattern5x241,`Pattern5x055,`Pattern5x759,`Pattern5x123,`Pattern5x471,`Pattern5x328,`Pattern5x091,`Pattern5x246,`Pattern5x054,`Pattern5x261,`Pattern5x131,`Pattern5x215,`Pattern5x263,`Pattern5x118,`LedgerC14,`Pattern5x716,`Pattern5x043,`Pattern5x251,`Pattern5x310,`Pattern5x478,`Pattern5x058,`Pattern5x079,`LedgerC15,`FiveEight,`FullRecords,`Known7,`Known8,`ExtraRecords,`TraceSafety,`SavedTables,`BlockSafety,`LookupSafe,`Residue7,`SevenBook,`Residue8,`ExactKeys,`SignedInput00,`SignedInput01,`SignedInput02,`SignedInput03,`SignedInput04,`SignedInput05,`SignedInput06,`SignedInput07,`SignedInput08,`SignedInput09,`SignedInput10,`SignedInput11,`SignedInput12,`SignedInput13,`SignedInput14,`SignedInput15,`SignedInput16,`SignedInput17,`SignedInput18,`SignedInput19,`SignedInput20,`SignedInput21,`SignedInput22,`SignedInput23,`SignedInput24,`SignedInput25,`SignedInput26,`SignedInput27,`SignedInput28,`SignedInput29,`SignedTables,`ResidualTask]).contains (env.header.moduleNames[i.toNat]!)

def bodyClosure (env : Environment) (root : Name) : CoreM (Std.HashSet Name) := do
  let mut todo := #[root]
  let mut seen := ({} : Std.HashSet Name)
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless familyModule env n do continue
    let some ci := env.find? n | throwError "Missing constant {n}"
    let some e := ci.value? true | continue
    for c in e.getUsedConstants do
      unless seen.contains c do todo := todo.push c
  return seen

def followsBody (q : Name) (targets : List Name) : CoreM Unit := do
  let refs ← bodyClosure (← getEnv) q
  for n in targets do
    unless refs.contains n do throwError "Missing proof {n} under {q}"
    IO.println s!"{q} reaches {n}"
#eval followsBody `Close105.minimum [`Close105.safe7,`Close105.certified7,`Close105.ready8,`Close105.LatestRows.verified,`Close105.ClosedRows.verified,`Close105.AddedRows.verified,`Close105.SixRows.verified,`Close105.FrequentRows.verified,`Close105.EightRows.verified,`Close105.BatchRows.verified,`Close105.LateEight.verified,`Close105.Remaining8.verified,`Close105.compactCertified,`Close105.compactOk,`Close105.saved,`L105.excludes,`L105.checkEq,`L105.rowsEq,`L105.evalEq,`L105.lineStep,`L105.blendEq,`L105.readEq,`L105.entryEq,`L105.projectionEq,`Chain105.excludes,`Chain105.evaluateOk,`Chain105.stepOk,`Chain105.combineOk,`Chain105.dualBlend,`Chain105.dualSlot,`Pack104.bankSafe,`Pack104.reuse,`Pack104.supplement,`Pack104.excludes,`Pack104.readZero,`Pack104.separate,`Pack104.blendFits,`Pack104.imageFits,`Pack104.mixOk,`Pack104.buildOk,`Pack104.family,`Pack104.pullBan,`Pack104.registerOk,`Pack104.insertOk,`Pack104.matrixOk,`Pack104.passOrder,`Pack104.passCatalog,`Pack104.passItem,`Pack104.excludeTrace,`Pack104.excludeLeaf,`Pack104.shortProof,`Pack104.FullRecords.verified,`Checks96.minimum,`Prime98.noZero,`Prime98.impossible,`Unary103.result,`Batch101.all,`Proposals.Eight13865.checked,`Proposals.Eight4553.checked,`Proposals.Eight14419.checked,`Proposals.Eight14412.checked,`Proposals.Eight14410.checked,`Proposals.Eight14417.checked,`Proposals.Eight4985.checked,`Close105.PartWide00.verified,`Proposals.Eight4987.checked,`Proposals.Eight4984.checked,`Proposals.Eight9707.checked,`Proposals.Eight4979.checked,`Proposals.Eight4980.checked,`Proposals.Eight1763.checked,`Proposals.Eight4986.checked,`Close105.PartWide01.verified,`Proposals.Seven371.checked,`Proposals.Seven469.checked,`Proposals.Seven461.checked,`Proposals.Seven462.checked,`Proposals.Seven443.checked,`Proposals.Seven441.checked,`Proposals.Seven457.checked,`Proposals.Seven259.checked,`Proposals.Seven496.checked,`Proposals.Seven458.checked,`Close105.PartSeven00.verified,`Proposals.Seven473.checked,`Proposals.Seven497.checked,`Proposals.Seven444.checked,`Proposals.Seven153.checked,`Proposals.Seven1107.checked,`Proposals.Seven505.checked,`Proposals.Seven151.checked,`Proposals.Seven706.checked,`Proposals.Seven147.checked,`Proposals.Seven440.checked,`Close105.PartSeven01.verified,`Proposals.Seven504.checked,`Proposals.Seven775.checked,`Proposals.Seven463.checked,`Proposals.Seven1012.checked,`Proposals.Seven284.checked,`Proposals.Seven704.checked,`Proposals.Seven214.checked,`Proposals.Seven454.checked,`Proposals.Seven260.checked,`Proposals.Seven765.checked,`Close105.PartSeven02.verified,`Proposals.Seven144.checked,`Proposals.Seven1010.checked,`Proposals.Seven283.checked,`Proposals.Seven152.checked,`Proposals.Seven258.checked,`Proposals.Seven361.checked,`Proposals.Seven485.checked,`Proposals.Seven736.checked,`Proposals.Seven703.checked,`Proposals.Seven163.checked,`Close105.PartSeven03.verified,`Proposals.Seven141.checked,`Proposals.Seven471.checked,`Proposals.Seven478.checked,`Proposals.Seven273.checked,`Proposals.Seven149.checked,`Proposals.Seven291.checked,`Proposals.Seven236.checked,`Proposals.Seven700.checked,`Proposals.Seven189.checked,`Proposals.Seven354.checked,`Close105.PartSeven04.verified,`Proposals.Seven1103.checked,`Proposals.Seven732.checked,`Proposals.Seven793.checked,`Proposals.Seven844.checked,`Proposals.Seven777.checked,`Proposals.Seven253.checked,`Proposals.Seven705.checked,`Proposals.Seven888.checked,`Proposals.Seven143.checked,`Proposals.Seven282.checked,`Close105.PartSeven05.verified,`Proposals.Seven1021.checked,`Proposals.Seven293.checked,`Proposals.Seven229.checked,`Proposals.Seven215.checked,`Proposals.Seven142.checked,`Proposals.Seven242.checked,`Proposals.Seven1244.checked,`Proposals.Seven239.checked,`Proposals.Seven1101.checked,`Proposals.Seven205.checked,`Close105.PartSeven06.verified,`Proposals.Seven439.checked,`Proposals.Seven488.checked,`Proposals.Seven240.checked,`Proposals.Seven174.checked,`Proposals.Seven481.checked,`Proposals.Seven495.checked,`Proposals.Seven735.checked,`Proposals.Seven249.checked,`Proposals.Seven289.checked,`Proposals.Seven483.checked,`Close105.PartSeven07.verified,`Proposals.Seven164.checked,`Proposals.Seven292.checked,`Proposals.Seven731.checked,`Proposals.Seven1097.checked,`Proposals.Seven831.checked,`Proposals.Seven176.checked,`Proposals.Seven228.checked,`Proposals.Seven177.checked,`Proposals.Seven1239.checked,`Proposals.Seven290.checked,`Close105.PartSeven08.verified,`Proposals.Seven476.checked,`Proposals.Seven246.checked,`Proposals.Seven146.checked,`Proposals.Seven987.checked,`Proposals.Seven917.checked,`Proposals.Seven889.checked,`Proposals.Seven477.checked,`Proposals.Seven921.checked,`Proposals.Seven334.checked,`Proposals.Seven503.checked,`Close105.PartSeven09.verified,`Proposals.Seven1092.checked,`Proposals.Seven265.checked,`Proposals.Seven227.checked,`Proposals.Seven893.checked,`Proposals.Seven296.checked,`Proposals.Seven1241.checked,`Proposals.Seven175.checked,`Proposals.Seven256.checked,`Proposals.Seven231.checked,`Proposals.Seven897.checked,`Close105.PartSeven10.verified,`Proposals.Seven1089.checked,`Proposals.Seven965.checked,`Proposals.Seven482.checked,`Proposals.Seven255.checked,`Proposals.Seven916.checked,`Proposals.Seven1250.checked,`Proposals.Seven968.checked,`Proposals.Seven796.checked,`Proposals.Seven1248.checked,`Proposals.Seven226.checked,`Close105.PartSeven11.verified,`Proposals.Seven234.checked,`Proposals.Seven307.checked,`Proposals.Seven1090.checked,`Proposals.Seven301.checked,`Proposals.Seven896.checked,`Proposals.Seven816.checked,`Proposals.Seven247.checked,`Proposals.Seven306.checked,`Proposals.Seven991.checked,`Proposals.Seven967.checked,`Close105.PartSeven12.verified,`Proposals.Seven241.checked,`Proposals.Seven270.checked,`Proposals.Seven1096.checked,`Proposals.Seven1240.checked,`Proposals.Seven336.checked,`Proposals.Seven305.checked,`Proposals.Seven966.checked,`Proposals.Seven817.checked,`Proposals.Seven1091.checked,`Proposals.Seven892.checked,`Close105.PartSeven13.verified,`Proposals.Seven1242.checked,`Proposals.Seven353.checked,`Proposals.Seven281.checked,`Proposals.Seven245.checked,`Proposals.Seven299.checked,`Proposals.Seven230.checked,`Proposals.Seven920.checked,`Proposals.Seven271.checked,`Proposals.Seven1238.checked,`Proposals.Seven1237.checked,`Close105.PartSeven14.verified,`Proposals.Seven331.checked,`Proposals.Seven329.checked,`Proposals.Seven298.checked,`Proposals.Seven351.checked,`Proposals.Seven333.checked,`Proposals.Seven349.checked,`Proposals.Seven233.checked,`Proposals.Seven894.checked,`Proposals.Seven1022.checked,`Proposals.Seven244.checked,`Close105.PartSeven15.verified,`Pack104.FiveSet000.core0,`Pack104.FiveSet000.core1,`Pack104.FiveSet000.core2,`Pack104.FiveSet000.core3,`Pack104.FiveSet000.core4,`Pack104.FiveSet000.verified,`Pack104.FiveSet001.core0,`Pack104.FiveSet001.core1,`Pack104.FiveSet001.core2,`Pack104.FiveSet001.core3,`Pack104.FiveSet001.core4,`Pack104.FiveSet001.verified,`Pack104.FiveSet002.core0,`Pack104.FiveSet002.core1,`Pack104.FiveSet002.core2,`Pack104.FiveSet002.core3,`Pack104.FiveSet002.core4,`Pack104.FiveSet002.verified,`Pack104.FiveSet003.core0,`Pack104.FiveSet003.core1,`Pack104.FiveSet003.core2,`Pack104.FiveSet003.core3,`Pack104.FiveSet003.core4,`Pack104.FiveSet003.verified,`Pack104.FiveSet004.core0,`Pack104.FiveSet004.core1,`Pack104.FiveSet004.core2,`Pack104.FiveSet004.core3,`Pack104.FiveSet004.core4,`Pack104.FiveSet004.verified,`Pack104.FiveSet005.core0,`Pack104.FiveSet005.core1,`Pack104.FiveSet005.core2,`Pack104.FiveSet005.core3,`Pack104.FiveSet005.core4,`Pack104.FiveSet005.verified,`Pack104.FiveSet006.core0,`Pack104.FiveSet006.core1,`Pack104.FiveSet006.core2,`Pack104.FiveSet006.core3,`Pack104.FiveSet006.core4,`Pack104.FiveSet006.verified,`Pack104.FiveSet007.core0,`Pack104.FiveSet007.core1,`Pack104.FiveSet007.core2,`Pack104.FiveSet007.core3,`Pack104.FiveSet007.core4,`Pack104.FiveSet007.verified,`Pack104.FiveSet008.core0,`Pack104.FiveSet008.core1,`Pack104.FiveSet008.core2,`Pack104.FiveSet008.core3,`Pack104.FiveSet008.core4,`Pack104.FiveSet008.verified,`Pack104.FiveSet009.core0,`Pack104.FiveSet009.core1,`Pack104.FiveSet009.core2,`Pack104.FiveSet009.core3,`Pack104.FiveSet009.core4,`Pack104.FiveSet009.verified,`Pack104.FiveSet010.core0,`Pack104.FiveSet010.core1,`Pack104.FiveSet010.core2,`Pack104.FiveSet010.core3,`Pack104.FiveSet010.core4,`Pack104.FiveSet010.verified,`Close105.PartFive00.verified,`Pack104.FiveSet011.core0,`Pack104.FiveSet011.core1,`Pack104.FiveSet011.core2,`Pack104.FiveSet011.core3,`Pack104.FiveSet011.core4,`Pack104.FiveSet011.verified,`Pack104.FiveSet012.core0,`Pack104.FiveSet012.core1,`Pack104.FiveSet012.core2,`Pack104.FiveSet012.core3,`Pack104.FiveSet012.core4,`Pack104.FiveSet012.verified,`Pack104.FiveSet013.core0,`Pack104.FiveSet013.core1,`Pack104.FiveSet013.core2,`Pack104.FiveSet013.core3,`Pack104.FiveSet013.core4,`Pack104.FiveSet013.verified,`Pack104.FiveSet014.core0,`Pack104.FiveSet014.core1,`Pack104.FiveSet014.core2,`Pack104.FiveSet014.core3,`Pack104.FiveSet014.core4,`Pack104.FiveSet014.verified,`Pack104.FiveSet015.core0,`Pack104.FiveSet015.core1,`Pack104.FiveSet015.core2,`Pack104.FiveSet015.core3,`Pack104.FiveSet015.core4,`Pack104.FiveSet015.verified,`Pack104.FiveSet016.core0,`Pack104.FiveSet016.core1,`Pack104.FiveSet016.core2,`Pack104.FiveSet016.core3,`Pack104.FiveSet016.core4,`Pack104.FiveSet016.verified,`Pack104.FiveSet017.core0,`Pack104.FiveSet017.core1,`Pack104.FiveSet017.core2,`Pack104.FiveSet017.core3,`Pack104.FiveSet017.core4,`Pack104.FiveSet017.verified,`Pack104.FiveSet018.core0,`Pack104.FiveSet018.core1,`Pack104.FiveSet018.core2,`Pack104.FiveSet018.core3,`Pack104.FiveSet018.core4,`Pack104.FiveSet018.verified,`Pack104.FiveSet019.core0,`Pack104.FiveSet019.core1,`Pack104.FiveSet019.core2,`Pack104.FiveSet019.core3,`Pack104.FiveSet019.core4,`Pack104.FiveSet019.verified,`Pack104.FiveSet020.core0,`Pack104.FiveSet020.core1,`Pack104.FiveSet020.core2,`Pack104.FiveSet020.core3,`Pack104.FiveSet020.core4,`Pack104.FiveSet020.verified,`Pack104.FiveSet021.core0,`Pack104.FiveSet021.core1,`Pack104.FiveSet021.core2,`Pack104.FiveSet021.core3,`Pack104.FiveSet021.core4,`Pack104.FiveSet021.verified,`Close105.PartFive01.verified,`Pack104.FiveSet022.core0,`Pack104.FiveSet022.core1,`Pack104.FiveSet022.core2,`Pack104.FiveSet022.core3,`Pack104.FiveSet022.core4,`Pack104.FiveSet022.verified,`Pack104.FiveSet023.core0,`Pack104.FiveSet023.core1,`Pack104.FiveSet023.core2,`Pack104.FiveSet023.core3,`Pack104.FiveSet023.core4,`Pack104.FiveSet023.verified,`Pack104.FiveSet024.core0,`Pack104.FiveSet024.core1,`Pack104.FiveSet024.core2,`Pack104.FiveSet024.core3,`Pack104.FiveSet024.core4,`Pack104.FiveSet024.verified,`Pack104.FiveSet025.core0,`Pack104.FiveSet025.core1,`Pack104.FiveSet025.core2,`Pack104.FiveSet025.core3,`Pack104.FiveSet025.core4,`Pack104.FiveSet025.verified,`Pack104.FiveSet026.core0,`Pack104.FiveSet026.core1,`Pack104.FiveSet026.core2,`Pack104.FiveSet026.core3,`Pack104.FiveSet026.core4,`Pack104.FiveSet026.verified,`Pack104.FiveSet027.core0,`Pack104.FiveSet027.core1,`Pack104.FiveSet027.core2,`Pack104.FiveSet027.core3,`Pack104.FiveSet027.core4,`Pack104.FiveSet027.verified,`Pack104.FiveSet028.core0,`Pack104.FiveSet028.core1,`Pack104.FiveSet028.core2,`Pack104.FiveSet028.core3,`Pack104.FiveSet028.core4,`Pack104.FiveSet028.verified,`Pack104.FiveSet029.core0,`Pack104.FiveSet029.core1,`Pack104.FiveSet029.core2,`Pack104.FiveSet029.core3,`Pack104.FiveSet029.core4,`Pack104.FiveSet029.verified,`Pack104.FiveSet030.core0,`Pack104.FiveSet030.core1,`Pack104.FiveSet030.core2,`Pack104.FiveSet030.core3,`Pack104.FiveSet030.core4,`Pack104.FiveSet030.verified,`Pack104.FiveSet031.core0,`Pack104.FiveSet031.core1,`Pack104.FiveSet031.core2,`Pack104.FiveSet031.core3,`Pack104.FiveSet031.core4,`Pack104.FiveSet031.verified,`Pack104.FiveSet032.core0,`Pack104.FiveSet032.core1,`Pack104.FiveSet032.core2,`Pack104.FiveSet032.core3,`Pack104.FiveSet032.core4,`Pack104.FiveSet032.verified,`Close105.PartFive02.verified,`Pack104.FiveSet033.core0,`Pack104.FiveSet033.core1,`Pack104.FiveSet033.core2,`Pack104.FiveSet033.core3,`Pack104.FiveSet033.core4,`Pack104.FiveSet033.verified,`Pack104.FiveSet034.core0,`Pack104.FiveSet034.core1,`Pack104.FiveSet034.core2,`Pack104.FiveSet034.core3,`Pack104.FiveSet034.core4,`Pack104.FiveSet034.verified,`Pack104.FiveSet035.core0,`Pack104.FiveSet035.core1,`Pack104.FiveSet035.core2,`Pack104.FiveSet035.core3,`Pack104.FiveSet035.core4,`Pack104.FiveSet035.verified,`Pack104.FiveSet036.core0,`Pack104.FiveSet036.core1,`Pack104.FiveSet036.core2,`Pack104.FiveSet036.core3,`Pack104.FiveSet036.core4,`Pack104.FiveSet036.verified,`Pack104.FiveSet037.core0,`Pack104.FiveSet037.core1,`Pack104.FiveSet037.core2,`Pack104.FiveSet037.core3,`Pack104.FiveSet037.core4,`Pack104.FiveSet037.verified,`Pack104.FiveSet038.core0,`Pack104.FiveSet038.core1,`Pack104.FiveSet038.core2,`Pack104.FiveSet038.core3,`Pack104.FiveSet038.core4,`Pack104.FiveSet038.verified,`Pack104.FiveSet039.core0,`Pack104.FiveSet039.core1,`Pack104.FiveSet039.core2,`Pack104.FiveSet039.core3,`Pack104.FiveSet039.core4,`Pack104.FiveSet039.verified,`Pack104.FiveSet040.core0,`Pack104.FiveSet040.core1,`Pack104.FiveSet040.core2,`Pack104.FiveSet040.core3,`Pack104.FiveSet040.core4,`Pack104.FiveSet040.verified,`Pack104.FiveSet041.core0,`Pack104.FiveSet041.core1,`Pack104.FiveSet041.core2,`Pack104.FiveSet041.core3,`Pack104.FiveSet041.core4,`Pack104.FiveSet041.verified,`Pack104.FiveSet042.core0,`Pack104.FiveSet042.core1,`Pack104.FiveSet042.core2,`Pack104.FiveSet042.core3,`Pack104.FiveSet042.core4,`Pack104.FiveSet042.verified,`Pack104.FiveSet043.core0,`Pack104.FiveSet043.core1,`Pack104.FiveSet043.core2,`Pack104.FiveSet043.core3,`Pack104.FiveSet043.core4,`Pack104.FiveSet043.verified,`Close105.PartFive03.verified,`Pack104.FiveSet044.core0,`Pack104.FiveSet044.core1,`Pack104.FiveSet044.core2,`Pack104.FiveSet044.core3,`Pack104.FiveSet044.core4,`Pack104.FiveSet044.verified,`Pack104.FiveSet045.core0,`Pack104.FiveSet045.core1,`Pack104.FiveSet045.core2,`Pack104.FiveSet045.core3,`Pack104.FiveSet045.core4,`Pack104.FiveSet045.verified,`Pack104.FiveSet046.core0,`Pack104.FiveSet046.core1,`Pack104.FiveSet046.core2,`Pack104.FiveSet046.core3,`Pack104.FiveSet046.core4,`Pack104.FiveSet046.verified,`Pack104.FiveSet047.core0,`Pack104.FiveSet047.core1,`Pack104.FiveSet047.core2,`Pack104.FiveSet047.core3,`Pack104.FiveSet047.core4,`Pack104.FiveSet047.verified,`Pack104.FiveSet048.core0,`Pack104.FiveSet048.core1,`Pack104.FiveSet048.core2,`Pack104.FiveSet048.core3,`Pack104.FiveSet048.core4,`Pack104.FiveSet048.verified,`Pack104.FiveSet049.core0,`Pack104.FiveSet049.core1,`Pack104.FiveSet049.core2,`Pack104.FiveSet049.core3,`Pack104.FiveSet049.core4,`Pack104.FiveSet049.verified,`Pack104.FiveSet050.core0,`Pack104.FiveSet050.core1,`Pack104.FiveSet050.core2,`Pack104.FiveSet050.core3,`Pack104.FiveSet050.core4,`Pack104.FiveSet050.verified,`Pack104.FiveSet051.core0,`Pack104.FiveSet051.core1,`Pack104.FiveSet051.core2,`Pack104.FiveSet051.core3,`Pack104.FiveSet051.core4,`Pack104.FiveSet051.verified,`Pack104.FiveSet052.core0,`Pack104.FiveSet052.core1,`Pack104.FiveSet052.core2,`Pack104.FiveSet052.core3,`Pack104.FiveSet052.core4,`Pack104.FiveSet052.verified,`Pack104.FiveSet053.core0,`Pack104.FiveSet053.core1,`Pack104.FiveSet053.core2,`Pack104.FiveSet053.core3,`Pack104.FiveSet053.core4,`Pack104.FiveSet053.verified,`Pack104.FiveSet054.core0,`Pack104.FiveSet054.core1,`Pack104.FiveSet054.core2,`Pack104.FiveSet054.core3,`Pack104.FiveSet054.core4,`Pack104.FiveSet054.verified,`Close105.PartFive04.verified,`Pack104.FiveSet055.core0,`Pack104.FiveSet055.core1,`Pack104.FiveSet055.core2,`Pack104.FiveSet055.core3,`Pack104.FiveSet055.core4,`Pack104.FiveSet055.verified,`Pack104.FiveSet056.core0,`Pack104.FiveSet056.core1,`Pack104.FiveSet056.core2,`Pack104.FiveSet056.core3,`Pack104.FiveSet056.core4,`Pack104.FiveSet056.verified,`Pack104.FiveSet057.core0,`Pack104.FiveSet057.core1,`Pack104.FiveSet057.core2,`Pack104.FiveSet057.core3,`Pack104.FiveSet057.core4,`Pack104.FiveSet057.verified,`Pack104.FiveSet058.core0,`Pack104.FiveSet058.core1,`Pack104.FiveSet058.core2,`Pack104.FiveSet058.core3,`Pack104.FiveSet058.core4,`Pack104.FiveSet058.verified,`Pack104.FiveSet059.core0,`Pack104.FiveSet059.core1,`Pack104.FiveSet059.core2,`Pack104.FiveSet059.core3,`Pack104.FiveSet059.core4,`Pack104.FiveSet059.verified,`Pack104.FiveSet060.core0,`Pack104.FiveSet060.core1,`Pack104.FiveSet060.core2,`Pack104.FiveSet060.core3,`Pack104.FiveSet060.core4,`Pack104.FiveSet060.verified,`Pack104.FiveSet061.core0,`Pack104.FiveSet061.core1,`Pack104.FiveSet061.core2,`Pack104.FiveSet061.core3,`Pack104.FiveSet061.core4,`Pack104.FiveSet061.verified,`Pack104.FiveSet062.core0,`Pack104.FiveSet062.core1,`Pack104.FiveSet062.core2,`Pack104.FiveSet062.core3,`Pack104.FiveSet062.core4,`Pack104.FiveSet062.verified,`Pack104.FiveSet063.core0,`Pack104.FiveSet063.core1,`Pack104.FiveSet063.core2,`Pack104.FiveSet063.core3,`Pack104.FiveSet063.core4,`Pack104.FiveSet063.verified,`Pack104.FiveSet064.core0,`Pack104.FiveSet064.core1,`Pack104.FiveSet064.core2,`Pack104.FiveSet064.core3,`Pack104.FiveSet064.core4,`Pack104.FiveSet064.verified,`Pack104.FiveSet065.core0,`Pack104.FiveSet065.core1,`Pack104.FiveSet065.core2,`Pack104.FiveSet065.core3,`Pack104.FiveSet065.core4,`Pack104.FiveSet065.verified,`Close105.PartFive05.verified,`Pack104.FiveSet066.core0,`Pack104.FiveSet066.core1,`Pack104.FiveSet066.core2,`Pack104.FiveSet066.core3,`Pack104.FiveSet066.core4,`Pack104.FiveSet066.verified,`Pack104.FiveSet067.core0,`Pack104.FiveSet067.core1,`Pack104.FiveSet067.core2,`Pack104.FiveSet067.core3,`Pack104.FiveSet067.core4,`Pack104.FiveSet067.verified,`Pack104.FiveSet068.core0,`Pack104.FiveSet068.core1,`Pack104.FiveSet068.core2,`Pack104.FiveSet068.core3,`Pack104.FiveSet068.core4,`Pack104.FiveSet068.verified,`Pack104.FiveSet069.core0,`Pack104.FiveSet069.core1,`Pack104.FiveSet069.core2,`Pack104.FiveSet069.core3,`Pack104.FiveSet069.core4,`Pack104.FiveSet069.verified,`Pack104.FiveSet070.core0,`Pack104.FiveSet070.core1,`Pack104.FiveSet070.core2,`Pack104.FiveSet070.core3,`Pack104.FiveSet070.core4,`Pack104.FiveSet070.verified,`Pack104.FiveSet071.core0,`Pack104.FiveSet071.core1,`Pack104.FiveSet071.core2,`Pack104.FiveSet071.core3,`Pack104.FiveSet071.core4,`Pack104.FiveSet071.verified,`Pack104.FiveSet072.core0,`Pack104.FiveSet072.core1,`Pack104.FiveSet072.core2,`Pack104.FiveSet072.core3,`Pack104.FiveSet072.core4,`Pack104.FiveSet072.verified,`Pack104.FiveSet073.core0,`Pack104.FiveSet073.core1,`Pack104.FiveSet073.core2,`Pack104.FiveSet073.core3,`Pack104.FiveSet073.core4,`Pack104.FiveSet073.verified,`Pack104.FiveSet074.core0,`Pack104.FiveSet074.core1,`Pack104.FiveSet074.core2,`Pack104.FiveSet074.core3,`Pack104.FiveSet074.core4,`Pack104.FiveSet074.verified,`Pack104.FiveSet075.core0,`Pack104.FiveSet075.core1,`Pack104.FiveSet075.core2,`Pack104.FiveSet075.core3,`Pack104.FiveSet075.core4,`Pack104.FiveSet075.verified,`Pack104.FiveSet076.core0,`Pack104.FiveSet076.core1,`Pack104.FiveSet076.core2,`Pack104.FiveSet076.core3,`Pack104.FiveSet076.core4,`Pack104.FiveSet076.verified,`Close105.PartFive06.verified,`Pack104.FiveSet077.core0,`Pack104.FiveSet077.core1,`Pack104.FiveSet077.core2,`Pack104.FiveSet077.core3,`Pack104.FiveSet077.core4,`Pack104.FiveSet077.verified,`Pack104.FiveSet078.core0,`Pack104.FiveSet078.core1,`Pack104.FiveSet078.core2,`Pack104.FiveSet078.core3,`Pack104.FiveSet078.core4,`Pack104.FiveSet078.verified,`Pack104.FiveSet079.core0,`Pack104.FiveSet079.core1,`Pack104.FiveSet079.core2,`Pack104.FiveSet079.core3,`Pack104.FiveSet079.core4,`Pack104.FiveSet079.verified,`Pack104.FiveSet080.core0,`Pack104.FiveSet080.core1,`Pack104.FiveSet080.core2,`Pack104.FiveSet080.core3,`Pack104.FiveSet080.core4,`Pack104.FiveSet080.verified,`Pack104.FiveSet081.core0,`Pack104.FiveSet081.core1,`Pack104.FiveSet081.core2,`Pack104.FiveSet081.core3,`Pack104.FiveSet081.core4,`Pack104.FiveSet081.verified,`Pack104.FiveSet082.core0,`Pack104.FiveSet082.core1,`Pack104.FiveSet082.core2,`Pack104.FiveSet082.core3,`Pack104.FiveSet082.core4,`Pack104.FiveSet082.verified,`Pack104.FiveSet083.core0,`Pack104.FiveSet083.core1,`Pack104.FiveSet083.core2,`Pack104.FiveSet083.core3,`Pack104.FiveSet083.core4,`Pack104.FiveSet083.verified,`Pack104.FiveSet084.core0,`Pack104.FiveSet084.core1,`Pack104.FiveSet084.core2,`Pack104.FiveSet084.core3,`Pack104.FiveSet084.core4,`Pack104.FiveSet084.verified,`Pack104.FiveSet085.core0,`Pack104.FiveSet085.core1,`Pack104.FiveSet085.core2,`Pack104.FiveSet085.core3,`Pack104.FiveSet085.core4,`Pack104.FiveSet085.verified,`Pack104.FiveSet086.core0,`Pack104.FiveSet086.core1,`Pack104.FiveSet086.core2,`Pack104.FiveSet086.core3,`Pack104.FiveSet086.core4,`Pack104.FiveSet086.verified,`Pack104.FiveSet087.core0,`Pack104.FiveSet087.core1,`Pack104.FiveSet087.core2,`Pack104.FiveSet087.core3,`Pack104.FiveSet087.core4,`Pack104.FiveSet087.verified,`Close105.PartFive07.verified,`Pack104.FiveSet088.core0,`Pack104.FiveSet088.core1,`Pack104.FiveSet088.core2,`Pack104.FiveSet088.core3,`Pack104.FiveSet088.core4,`Pack104.FiveSet088.verified,`Pack104.FiveSet089.core0,`Pack104.FiveSet089.core1,`Pack104.FiveSet089.core2,`Pack104.FiveSet089.core3,`Pack104.FiveSet089.core4,`Pack104.FiveSet089.verified,`Pack104.FiveSet090.core0,`Pack104.FiveSet090.core1,`Pack104.FiveSet090.core2,`Pack104.FiveSet090.core3,`Pack104.FiveSet090.core4,`Pack104.FiveSet090.verified,`Pack104.FiveSet091.core0,`Pack104.FiveSet091.core1,`Pack104.FiveSet091.core2,`Pack104.FiveSet091.core3,`Pack104.FiveSet091.core4,`Pack104.FiveSet091.verified,`Pack104.FiveSet092.core0,`Pack104.FiveSet092.core1,`Pack104.FiveSet092.core2,`Pack104.FiveSet092.core3,`Pack104.FiveSet092.core4,`Pack104.FiveSet092.verified,`Pack104.FiveSet093.core0,`Pack104.FiveSet093.core1,`Pack104.FiveSet093.core2,`Pack104.FiveSet093.core3,`Pack104.FiveSet093.core4,`Pack104.FiveSet093.verified,`Pack104.FiveSet094.core0,`Pack104.FiveSet094.core1,`Pack104.FiveSet094.core2,`Pack104.FiveSet094.core3,`Pack104.FiveSet094.core4,`Pack104.FiveSet094.verified,`Pack104.FiveSet095.core0,`Pack104.FiveSet095.core1,`Pack104.FiveSet095.core2,`Pack104.FiveSet095.core3,`Pack104.FiveSet095.core4,`Pack104.FiveSet095.verified,`Pack104.FiveSet096.core0,`Pack104.FiveSet096.core1,`Pack104.FiveSet096.core2,`Pack104.FiveSet096.core3,`Pack104.FiveSet096.core4,`Pack104.FiveSet096.verified,`Pack104.FiveSet097.core0,`Pack104.FiveSet097.core1,`Pack104.FiveSet097.core2,`Pack104.FiveSet097.core3,`Pack104.FiveSet097.core4,`Pack104.FiveSet097.verified,`Pack104.FiveSet098.core0,`Pack104.FiveSet098.core1,`Pack104.FiveSet098.core2,`Pack104.FiveSet098.core3,`Pack104.FiveSet098.core4,`Pack104.FiveSet098.verified,`Close105.PartFive08.verified,`Pack104.FiveSet099.core0,`Pack104.FiveSet099.core1,`Pack104.FiveSet099.core2,`Pack104.FiveSet099.core3,`Pack104.FiveSet099.core4,`Pack104.FiveSet099.verified,`Pack104.FiveSet100.core0,`Pack104.FiveSet100.core1,`Pack104.FiveSet100.core2,`Pack104.FiveSet100.core3,`Pack104.FiveSet100.core4,`Pack104.FiveSet100.verified,`Pack104.FiveSet101.core0,`Pack104.FiveSet101.core1,`Pack104.FiveSet101.core2,`Pack104.FiveSet101.core3,`Pack104.FiveSet101.core4,`Pack104.FiveSet101.verified,`Pack104.FiveSet102.core0,`Pack104.FiveSet102.core1,`Pack104.FiveSet102.core2,`Pack104.FiveSet102.core3,`Pack104.FiveSet102.core4,`Pack104.FiveSet102.verified,`Pack104.FiveSet103.core0,`Pack104.FiveSet103.core1,`Pack104.FiveSet103.core2,`Pack104.FiveSet103.core3,`Pack104.FiveSet103.core4,`Pack104.FiveSet103.verified,`Pack104.FiveSet104.core0,`Pack104.FiveSet104.core1,`Pack104.FiveSet104.core2,`Pack104.FiveSet104.core3,`Pack104.FiveSet104.core4,`Pack104.FiveSet104.verified,`Pack104.FiveSet105.core0,`Pack104.FiveSet105.core1,`Pack104.FiveSet105.core2,`Pack104.FiveSet105.core3,`Pack104.FiveSet105.core4,`Pack104.FiveSet105.verified,`Pack104.FiveSet106.core0,`Pack104.FiveSet106.core1,`Pack104.FiveSet106.core2,`Pack104.FiveSet106.core3,`Pack104.FiveSet106.core4,`Pack104.FiveSet106.verified,`Pack104.FiveSet107.core0,`Pack104.FiveSet107.core1,`Pack104.FiveSet107.core2,`Pack104.FiveSet107.core3,`Pack104.FiveSet107.core4,`Pack104.FiveSet107.verified,`Pack104.FiveSet108.core0,`Pack104.FiveSet108.core1,`Pack104.FiveSet108.core2,`Pack104.FiveSet108.core3,`Pack104.FiveSet108.core4,`Pack104.FiveSet108.verified,`Pack104.FiveSet109.core0,`Pack104.FiveSet109.core1,`Pack104.FiveSet109.core2,`Pack104.FiveSet109.core3,`Pack104.FiveSet109.core4,`Pack104.FiveSet109.verified,`Close105.PartFive09.verified,`Proposals.Eight10036.checked,`Proposals.Eight9838.checked,`Proposals.Eight9916.checked,`Proposals.Eight9924.checked,`Proposals.Eight10940.checked,`Proposals.Eight9915.checked,`Proposals.Eight10052.checked,`Proposals.Eight9872.checked,`Proposals.Eight10930.checked,`Proposals.Eight9864.checked,`Proposals.Eight10038.checked,`Close105.PartHot00.verified,`Proposals.Eight10037.checked,`Proposals.Eight9840.checked,`Proposals.Eight9839.checked,`Proposals.Eight10092.checked,`Proposals.Eight10091.checked,`Proposals.Eight10987.checked,`Proposals.Eight9973.checked,`Proposals.Eight11011.checked,`Proposals.Eight10026.checked,`Proposals.Eight10911.checked,`Proposals.Eight9823.checked,`Close105.PartHot01.verified,`Proposals.Eight9826.checked,`Proposals.Eight10933.checked,`Proposals.Eight9894.checked,`Proposals.Eight11021.checked,`Proposals.Eight10055.checked,`Proposals.Eight10054.checked,`Proposals.Eight9867.checked,`Proposals.Eight9866.checked,`Proposals.Eight11013.checked,`Proposals.Eight10030.checked,`Proposals.Eight10059.checked,`Close105.PartHot02.verified,`Proposals.Eight10914.checked,`Proposals.Eight9832.checked,`Proposals.Eight10028.checked,`Proposals.Eight9874.checked,`Proposals.Eight10931.checked,`Proposals.Eight10027.checked,`Proposals.Eight9825.checked,`Proposals.Eight9830.checked,`Proposals.Eight9829.checked,`Proposals.Eight10912.checked,`Proposals.Eight9901.checked,`Close105.PartHot03.verified,`Proposals.Eight10074.checked,`Proposals.Eight11027.checked,`Proposals.Eight10043.checked,`Proposals.Eight10042.checked,`Proposals.Eight9856.checked,`Proposals.Eight9824.checked,`Proposals.Eight11014.checked,`Proposals.Eight9855.checked,`Proposals.Eight10079.checked,`Proposals.Eight10032.checked,`Proposals.Eight10921.checked,`Close105.PartHot04.verified,`Proposals.Eight9834.checked,`Proposals.Eight10934.checked,`Proposals.Eight9895.checked,`Proposals.Eight10936.checked,`Proposals.Eight9900.checked,`Proposals.Eight10053.checked,`Proposals.Eight10068.checked,`Proposals.Eight11025.checked,`Proposals.Eight9865.checked,`Proposals.Eight11486.checked,`Proposals.Eight9896.checked,`Close105.PartHot05.verified,`Proposals.Eight11478.checked,`Proposals.Eight10704.checked,`Proposals.Eight10705.checked,`Proposals.Eight10583.checked,`Proposals.Eight10584.checked,`Proposals.Eight10109.checked,`Proposals.Eight11045.checked,`Proposals.Eight11480.checked,`Proposals.Eight10075.checked,`Proposals.Eight10069.checked,`Proposals.Eight10758.checked,`Close105.PartHot06.verified,`Pack104.SixSet000.core0,`Pack104.SixSet000.core1,`Pack104.SixSet000.verified,`Pack104.SixSet001.core0,`Pack104.SixSet001.core1,`Pack104.SixSet001.verified,`Pack104.SixSet002.core0,`Pack104.SixSet002.core1,`Pack104.SixSet002.verified,`Pack104.SixSet003.core0,`Pack104.SixSet003.core1,`Pack104.SixSet003.verified,`Pack104.SixSet004.core0,`Pack104.SixSet004.core1,`Pack104.SixSet004.verified,`Pack104.SixSet005.core0,`Pack104.SixSet005.core1,`Pack104.SixSet005.verified,`Pack104.SixSet006.core0,`Pack104.SixSet006.core1,`Pack104.SixSet006.verified,`Pack104.SixSet007.core0,`Pack104.SixSet007.core1,`Pack104.SixSet007.verified,`Pack104.SixSet008.core0,`Pack104.SixSet008.core1,`Pack104.SixSet008.verified,`Pack104.SixSet009.core0,`Pack104.SixSet009.core1,`Pack104.SixSet009.verified,`Close105.PartSix00.verified,`Pack104.SixSet010.core0,`Pack104.SixSet010.core1,`Pack104.SixSet010.verified,`Pack104.SixSet011.core0,`Pack104.SixSet011.core1,`Pack104.SixSet011.verified,`Pack104.SixSet012.core0,`Pack104.SixSet012.core1,`Pack104.SixSet012.verified,`Pack104.SixSet013.core0,`Pack104.SixSet013.core1,`Pack104.SixSet013.verified,`Pack104.SixSet014.core0,`Pack104.SixSet014.core1,`Pack104.SixSet014.verified,`Pack104.SixSet015.core0,`Pack104.SixSet015.core1,`Pack104.SixSet015.verified,`Pack104.SixSet016.core0,`Pack104.SixSet016.core1,`Pack104.SixSet016.verified,`Pack104.SixSet017.core0,`Pack104.SixSet017.core1,`Pack104.SixSet017.verified,`Pack104.SixSet018.core0,`Pack104.SixSet018.core1,`Pack104.SixSet018.verified,`Pack104.SixSet019.core0,`Pack104.SixSet019.core1,`Pack104.SixSet019.verified,`Close105.PartSix01.verified,`Pack104.SixSet020.core0,`Pack104.SixSet020.verified,`Pack104.SixSet100.core0,`Pack104.SixSet100.core1,`Pack104.SixSet100.verified,`Pack104.SixSet101.core0,`Pack104.SixSet101.core1,`Pack104.SixSet101.verified,`Pack104.SixSet102.core0,`Pack104.SixSet102.core1,`Pack104.SixSet102.verified,`Pack104.SixSet103.core0,`Pack104.SixSet103.core1,`Pack104.SixSet103.verified,`Pack104.SixSet104.core0,`Pack104.SixSet104.core1,`Pack104.SixSet104.verified,`Pack104.SixSet105.core0,`Pack104.SixSet105.core1,`Pack104.SixSet105.verified,`Pack104.SixSet106.core0,`Pack104.SixSet106.core1,`Pack104.SixSet106.verified,`Pack104.SixSet107.core0,`Pack104.SixSet107.core1,`Pack104.SixSet107.verified,`Pack104.SixSet108.core0,`Pack104.SixSet108.core1,`Pack104.SixSet108.verified,`Close105.PartSix02.verified,`Pack104.SixSet109.core0,`Pack104.SixSet109.core1,`Pack104.SixSet109.verified,`Pack104.SixSet110.core0,`Pack104.SixSet110.core1,`Pack104.SixSet110.verified,`Pack104.SixSet111.core0,`Pack104.SixSet111.core1,`Pack104.SixSet111.verified,`Pack104.SixSet112.core0,`Pack104.SixSet112.verified,`Pack104.SixSet200.core0,`Pack104.SixSet200.core1,`Pack104.SixSet200.verified,`Pack104.SixSet201.core0,`Pack104.SixSet201.core1,`Pack104.SixSet201.verified,`Pack104.SixSet202.core0,`Pack104.SixSet202.core1,`Pack104.SixSet202.verified,`Pack104.SixSet203.core0,`Pack104.SixSet203.core1,`Pack104.SixSet203.verified,`Pack104.SixSet204.core0,`Pack104.SixSet204.core1,`Pack104.SixSet204.verified,`Pack104.SixSet205.core0,`Pack104.SixSet205.core1,`Pack104.SixSet205.verified,`Close105.PartSix03.verified,`Pack104.SixSet206.core0,`Pack104.SixSet206.core1,`Pack104.SixSet206.verified,`Pack104.SixSet207.core0,`Pack104.SixSet207.core1,`Pack104.SixSet207.verified,`Pack104.SixSet208.core0,`Pack104.SixSet208.core1,`Pack104.SixSet208.verified,`Pack104.SixSet209.core0,`Pack104.SixSet209.core1,`Pack104.SixSet209.verified,`Pack104.SixSet210.core0,`Pack104.SixSet210.core1,`Pack104.SixSet210.verified,`Pack104.SixSet211.core0,`Pack104.SixSet211.core1,`Pack104.SixSet211.verified,`Pack104.SixSet212.core0,`Pack104.SixSet212.core1,`Pack104.SixSet212.verified,`Pack104.SixSet213.core0,`Pack104.SixSet213.core1,`Pack104.SixSet213.verified,`Pack104.SixSet214.core0,`Pack104.SixSet214.core1,`Pack104.SixSet214.verified,`Pack104.SixSet215.core0,`Pack104.SixSet215.core1,`Pack104.SixSet215.verified,`Close105.PartSix04.verified,`Pack104.SixSet216.core0,`Pack104.SixSet216.core1,`Pack104.SixSet216.verified,`Pack104.SixSet217.core0,`Pack104.SixSet217.core1,`Pack104.SixSet217.verified,`Pack104.SixSet218.core0,`Pack104.SixSet218.core1,`Pack104.SixSet218.verified,`Pack104.SixSet219.core0,`Pack104.SixSet219.core1,`Pack104.SixSet219.verified,`Pack104.SixSet220.core0,`Pack104.SixSet220.core1,`Pack104.SixSet220.verified,`Pack104.SixSet221.core0,`Pack104.SixSet221.core1,`Pack104.SixSet221.verified,`Pack104.SixSet222.core0,`Pack104.SixSet222.core1,`Pack104.SixSet222.verified,`Pack104.SixSet223.core0,`Pack104.SixSet223.core1,`Pack104.SixSet223.verified,`Pack104.SixSet224.core0,`Pack104.SixSet224.core1,`Pack104.SixSet224.verified,`Pack104.SixSet225.core0,`Pack104.SixSet225.verified,`Close105.PartSix05.verified,`Pack104.SixSet300.core0,`Pack104.SixSet300.core1,`Pack104.SixSet300.verified,`Pack104.SixSet301.core0,`Pack104.SixSet301.core1,`Pack104.SixSet301.verified,`Pack104.SixSet302.core0,`Pack104.SixSet302.core1,`Pack104.SixSet302.verified,`Pack104.SixSet303.core0,`Pack104.SixSet303.core1,`Pack104.SixSet303.verified,`Pack104.SixSet304.core0,`Pack104.SixSet304.core1,`Pack104.SixSet304.verified,`Pack104.SixSet305.core0,`Pack104.SixSet305.core1,`Pack104.SixSet305.verified,`Pack104.SixSet306.core0,`Pack104.SixSet306.core1,`Pack104.SixSet306.verified,`Pack104.SixSet307.core0,`Pack104.SixSet307.core1,`Pack104.SixSet307.verified,`Pack104.SixSet308.core0,`Pack104.SixSet308.core1,`Pack104.SixSet308.verified,`Pack104.SixSet309.core0,`Pack104.SixSet309.core1,`Pack104.SixSet309.verified,`Close105.PartSix06.verified,`Pack104.SixSet310.core0,`Pack104.SixSet310.core1,`Pack104.SixSet310.verified,`Pack104.SixSet311.core0,`Pack104.SixSet311.core1,`Pack104.SixSet311.verified,`Pack104.SixSet312.core0,`Pack104.SixSet312.verified,`Pack104.SixSet400.core0,`Pack104.SixSet400.core1,`Pack104.SixSet400.verified,`Pack104.SixSet401.core0,`Pack104.SixSet401.verified,`Pack104.SixSet500.core0,`Pack104.SixSet500.core1,`Pack104.SixSet500.verified,`Pack104.SixSet501.core0,`Pack104.SixSet501.core1,`Pack104.SixSet501.verified,`Pack104.SixSet502.core0,`Pack104.SixSet502.core1,`Pack104.SixSet502.verified,`Pack104.SixSet503.core0,`Pack104.SixSet503.core1,`Pack104.SixSet503.verified,`Pack104.SixSet504.core0,`Pack104.SixSet504.core1,`Pack104.SixSet504.verified,`Close105.PartSix07.verified,`Pack104.SixSet505.core0,`Pack104.SixSet505.core1,`Pack104.SixSet505.verified,`Pack104.SixSet506.core0,`Pack104.SixSet506.core1,`Pack104.SixSet506.verified,`Pack104.SixSet507.core0,`Pack104.SixSet507.verified,`Close105.PartSix08.verified]
#eval followsBody `Close105.covers7 [`Close105.certified7,`Close105.ClosedRows.verified,`Pack104.demand7,`Pack104.lookupExists,`Close105.compactCertified]
#eval followsBody `Close105.seven [`Close105.safe7,`Pack104.passOrder,`Checks96.seven]
#eval followsBody `Close105.eight [`Close105.ready8,`Pack104.passOrder,`Checks96.eight]
#eval followsBody `Close105.exactBank [`Close105.exactRequired,`Close105.ready8,`Close105.total7,`Close105.safe7,`Pack104.demand8,`Close105.split8]
#eval followsBody `Close105.pointwise [`Pack104.restOk,`Pack104.SignedTables.verified,`Pack104.literal,`Close105.safe7,`Close105.ready8]
#eval followsBody `Close105.original [`Close105.minimum,`Pack104.oldRule,`Pack104.legacy]
#eval followsBody `Close105.sameTable [`Pack104.ready,`Pack104.both,`Close105.LatestRows.verified]
#eval followsBody `Close105.installed8 [`Close105.accounting8,`Pack104.installKeys,`Close105.LatestRows.verified,`Pack104.lookupExists]
#eval followsBody `Close105.available [`Close105.LatestRows.verified,`Pack104.lookupExists,`Close105.domain]
#eval followsBody `Close105.exactGap [`Close105.absent,`Close105.distinct,`Close105.partition,`Close105.domain,`Close105.archive,`Close105.accounting,`Close105.asked,`Close105.Remaining8.verified,`Pack104.allDemand,`Pack104.demand7,`Close105.accounting8]
#eval followsBody `Close105.afterFive [`Close105.AddedRows.verified,`Close105.OpenEight.verified]
#eval followsBody `Close105.afterSix [`Close105.LateEight.verified,`Close105.Remaining8.verified]
#eval followsBody `Close105.byFive [`Close105.compareTwelve,`Pack104.AlternateFive.verified,`Pack104.reuse]
#eval followsBody `Close105.firstCut [`Close105.subrows,`Proposals.Eight1763.checked,`L105.excludes]
#eval followsBody `Close105.secondCut [`Close105.subrows,`Proposals.Eight9707.checked,`L105.excludes]
#eval followsBody `Close105.splitFourteen [`Close105.PartWide00.verified,`Close105.PartWide01.verified,`Pack104.AlternateFive.verified]
#check Chain105.dualZero
#print axioms Chain105.dualZero
#check Chain105.dualSlot
#print axioms Chain105.dualSlot
#check Chain105.dualBlend
#print axioms Chain105.dualBlend
#check Chain105.combineOk
#print axioms Chain105.combineOk
#check Chain105.stepOk
#print axioms Chain105.stepOk
#check Chain105.evaluateOk
#print axioms Chain105.evaluateOk
#check Chain105.consequence
#print axioms Chain105.consequence
#check Chain105.excludes
#print axioms Chain105.excludes
#check L105.blendEq
#print axioms L105.blendEq
#check L105.posEq
#print axioms L105.posEq
#check L105.doneEq
#print axioms L105.doneEq
#check L105.turnEq
#print axioms L105.turnEq
#check L105.slotEq
#print axioms L105.slotEq
#check L105.spotEq
#print axioms L105.spotEq
#check L105.upEq
#print axioms L105.upEq
#check L105.emptyEq
#print axioms L105.emptyEq
#check L105.readEq
#print axioms L105.readEq
#check L105.lineZero
#print axioms L105.lineZero
#check L105.lineStep
#print axioms L105.lineStep
#check L105.imageEq
#print axioms L105.imageEq
#check L105.mixEq
#print axioms L105.mixEq
#check L105.sumEq
#print axioms L105.sumEq
#check L105.paintEq
#print axioms L105.paintEq
#check L105.entryEq
#print axioms L105.entryEq
#check L105.projectionEq
#print axioms L105.projectionEq
#check L105.beginEq
#print axioms L105.beginEq
#check L105.validEq
#print axioms L105.validEq
#check L105.extendEq
#print axioms L105.extendEq
#check L105.rowsEq
#print axioms L105.rowsEq
#check L105.outputEq
#print axioms L105.outputEq
#check L105.moveEq
#print axioms L105.moveEq
#check L105.evalEq
#print axioms L105.evalEq
#check L105.checkEq
#print axioms L105.checkEq
#check L105.excludes
#print axioms L105.excludes
#check Pack104.AlternateFive.core0
#print axioms Pack104.AlternateFive.core0
#check Pack104.AlternateFive.tested0
#print axioms Pack104.AlternateFive.tested0
#check Pack104.AlternateFive.proved
#print axioms Pack104.AlternateFive.proved
#check Pack104.AlternateFive.verified
#print axioms Pack104.AlternateFive.verified
#check Close105.saved
#print axioms Close105.saved
#check Proposals.Eight13865.checked
#print axioms Proposals.Eight13865.checked
#check Proposals.Eight4553.checked
#print axioms Proposals.Eight4553.checked
#check Proposals.Eight14419.checked
#print axioms Proposals.Eight14419.checked
#check Proposals.Eight14412.checked
#print axioms Proposals.Eight14412.checked
#check Proposals.Eight14410.checked
#print axioms Proposals.Eight14410.checked
#check Proposals.Eight14417.checked
#print axioms Proposals.Eight14417.checked
#check Proposals.Eight4985.checked
#print axioms Proposals.Eight4985.checked
#check Close105.PartWide00.verified
#print axioms Close105.PartWide00.verified
#check Proposals.Eight4987.checked
#print axioms Proposals.Eight4987.checked
#check Proposals.Eight4984.checked
#print axioms Proposals.Eight4984.checked
#check Proposals.Eight9707.checked
#print axioms Proposals.Eight9707.checked
#check Proposals.Eight4979.checked
#print axioms Proposals.Eight4979.checked
#check Proposals.Eight4980.checked
#print axioms Proposals.Eight4980.checked
#check Proposals.Eight1763.checked
#print axioms Proposals.Eight1763.checked
#check Proposals.Eight4986.checked
#print axioms Proposals.Eight4986.checked
#check Close105.PartWide01.verified
#print axioms Close105.PartWide01.verified
#check Close105.subrows
#print axioms Close105.subrows
#check Close105.firstCut
#print axioms Close105.firstCut
#check Close105.secondCut
#print axioms Close105.secondCut
#check Close105.compareTwelve
#print axioms Close105.compareTwelve
#check Close105.agreeRows
#print axioms Close105.agreeRows
#check Close105.byFive
#print axioms Close105.byFive
#check Close105.splitFourteen
#print axioms Close105.splitFourteen
#check Proposals.Seven371.checked
#print axioms Proposals.Seven371.checked
#check Proposals.Seven469.checked
#print axioms Proposals.Seven469.checked
#check Proposals.Seven461.checked
#print axioms Proposals.Seven461.checked
#check Proposals.Seven462.checked
#print axioms Proposals.Seven462.checked
#check Proposals.Seven443.checked
#print axioms Proposals.Seven443.checked
#check Proposals.Seven441.checked
#print axioms Proposals.Seven441.checked
#check Proposals.Seven457.checked
#print axioms Proposals.Seven457.checked
#check Proposals.Seven259.checked
#print axioms Proposals.Seven259.checked
#check Proposals.Seven496.checked
#print axioms Proposals.Seven496.checked
#check Proposals.Seven458.checked
#print axioms Proposals.Seven458.checked
#check Close105.PartSeven00.verified
#print axioms Close105.PartSeven00.verified
#check Proposals.Seven473.checked
#print axioms Proposals.Seven473.checked
#check Proposals.Seven497.checked
#print axioms Proposals.Seven497.checked
#check Proposals.Seven444.checked
#print axioms Proposals.Seven444.checked
#check Proposals.Seven153.checked
#print axioms Proposals.Seven153.checked
#check Proposals.Seven1107.checked
#print axioms Proposals.Seven1107.checked
#check Proposals.Seven505.checked
#print axioms Proposals.Seven505.checked
#check Proposals.Seven151.checked
#print axioms Proposals.Seven151.checked
#check Proposals.Seven706.checked
#print axioms Proposals.Seven706.checked
#check Proposals.Seven147.checked
#print axioms Proposals.Seven147.checked
#check Proposals.Seven440.checked
#print axioms Proposals.Seven440.checked
#check Close105.PartSeven01.verified
#print axioms Close105.PartSeven01.verified
#check Proposals.Seven504.checked
#print axioms Proposals.Seven504.checked
#check Proposals.Seven775.checked
#print axioms Proposals.Seven775.checked
#check Proposals.Seven463.checked
#print axioms Proposals.Seven463.checked
#check Proposals.Seven1012.checked
#print axioms Proposals.Seven1012.checked
#check Proposals.Seven284.checked
#print axioms Proposals.Seven284.checked
#check Proposals.Seven704.checked
#print axioms Proposals.Seven704.checked
#check Proposals.Seven214.checked
#print axioms Proposals.Seven214.checked
#check Proposals.Seven454.checked
#print axioms Proposals.Seven454.checked
#check Proposals.Seven260.checked
#print axioms Proposals.Seven260.checked
#check Proposals.Seven765.checked
#print axioms Proposals.Seven765.checked
#check Close105.PartSeven02.verified
#print axioms Close105.PartSeven02.verified
#check Proposals.Seven144.checked
#print axioms Proposals.Seven144.checked
#check Proposals.Seven1010.checked
#print axioms Proposals.Seven1010.checked
#check Proposals.Seven283.checked
#print axioms Proposals.Seven283.checked
#check Proposals.Seven152.checked
#print axioms Proposals.Seven152.checked
#check Proposals.Seven258.checked
#print axioms Proposals.Seven258.checked
#check Proposals.Seven361.checked
#print axioms Proposals.Seven361.checked
#check Proposals.Seven485.checked
#print axioms Proposals.Seven485.checked
#check Proposals.Seven736.checked
#print axioms Proposals.Seven736.checked
#check Proposals.Seven703.checked
#print axioms Proposals.Seven703.checked
#check Proposals.Seven163.checked
#print axioms Proposals.Seven163.checked
#check Close105.PartSeven03.verified
#print axioms Close105.PartSeven03.verified
#check Proposals.Seven141.checked
#print axioms Proposals.Seven141.checked
#check Proposals.Seven471.checked
#print axioms Proposals.Seven471.checked
#check Proposals.Seven478.checked
#print axioms Proposals.Seven478.checked
#check Proposals.Seven273.checked
#print axioms Proposals.Seven273.checked
#check Proposals.Seven149.checked
#print axioms Proposals.Seven149.checked
#check Proposals.Seven291.checked
#print axioms Proposals.Seven291.checked
#check Proposals.Seven236.checked
#print axioms Proposals.Seven236.checked
#check Proposals.Seven700.checked
#print axioms Proposals.Seven700.checked
#check Proposals.Seven189.checked
#print axioms Proposals.Seven189.checked
#check Proposals.Seven354.checked
#print axioms Proposals.Seven354.checked
#check Close105.PartSeven04.verified
#print axioms Close105.PartSeven04.verified
#check Proposals.Seven1103.checked
#print axioms Proposals.Seven1103.checked
#check Proposals.Seven732.checked
#print axioms Proposals.Seven732.checked
#check Proposals.Seven793.checked
#print axioms Proposals.Seven793.checked
#check Proposals.Seven844.checked
#print axioms Proposals.Seven844.checked
#check Proposals.Seven777.checked
#print axioms Proposals.Seven777.checked
#check Proposals.Seven253.checked
#print axioms Proposals.Seven253.checked
#check Proposals.Seven705.checked
#print axioms Proposals.Seven705.checked
#check Proposals.Seven888.checked
#print axioms Proposals.Seven888.checked
#check Proposals.Seven143.checked
#print axioms Proposals.Seven143.checked
#check Proposals.Seven282.checked
#print axioms Proposals.Seven282.checked
#check Close105.PartSeven05.verified
#print axioms Close105.PartSeven05.verified
#check Proposals.Seven1021.checked
#print axioms Proposals.Seven1021.checked
#check Proposals.Seven293.checked
#print axioms Proposals.Seven293.checked
#check Proposals.Seven229.checked
#print axioms Proposals.Seven229.checked
#check Proposals.Seven215.checked
#print axioms Proposals.Seven215.checked
#check Proposals.Seven142.checked
#print axioms Proposals.Seven142.checked
#check Proposals.Seven242.checked
#print axioms Proposals.Seven242.checked
#check Proposals.Seven1244.checked
#print axioms Proposals.Seven1244.checked
#check Proposals.Seven239.checked
#print axioms Proposals.Seven239.checked
#check Proposals.Seven1101.checked
#print axioms Proposals.Seven1101.checked
#check Proposals.Seven205.checked
#print axioms Proposals.Seven205.checked
#check Close105.PartSeven06.verified
#print axioms Close105.PartSeven06.verified
#check Proposals.Seven439.checked
#print axioms Proposals.Seven439.checked
#check Proposals.Seven488.checked
#print axioms Proposals.Seven488.checked
#check Proposals.Seven240.checked
#print axioms Proposals.Seven240.checked
#check Proposals.Seven174.checked
#print axioms Proposals.Seven174.checked
#check Proposals.Seven481.checked
#print axioms Proposals.Seven481.checked
#check Proposals.Seven495.checked
#print axioms Proposals.Seven495.checked
#check Proposals.Seven735.checked
#print axioms Proposals.Seven735.checked
#check Proposals.Seven249.checked
#print axioms Proposals.Seven249.checked
#check Proposals.Seven289.checked
#print axioms Proposals.Seven289.checked
#check Proposals.Seven483.checked
#print axioms Proposals.Seven483.checked
#check Close105.PartSeven07.verified
#print axioms Close105.PartSeven07.verified
#check Proposals.Seven164.checked
#print axioms Proposals.Seven164.checked
#check Proposals.Seven292.checked
#print axioms Proposals.Seven292.checked
#check Proposals.Seven731.checked
#print axioms Proposals.Seven731.checked
#check Proposals.Seven1097.checked
#print axioms Proposals.Seven1097.checked
#check Proposals.Seven831.checked
#print axioms Proposals.Seven831.checked
#check Proposals.Seven176.checked
#print axioms Proposals.Seven176.checked
#check Proposals.Seven228.checked
#print axioms Proposals.Seven228.checked
#check Proposals.Seven177.checked
#print axioms Proposals.Seven177.checked
#check Proposals.Seven1239.checked
#print axioms Proposals.Seven1239.checked
#check Proposals.Seven290.checked
#print axioms Proposals.Seven290.checked
#check Close105.PartSeven08.verified
#print axioms Close105.PartSeven08.verified
#check Proposals.Seven476.checked
#print axioms Proposals.Seven476.checked
#check Proposals.Seven246.checked
#print axioms Proposals.Seven246.checked
#check Proposals.Seven146.checked
#print axioms Proposals.Seven146.checked
#check Proposals.Seven987.checked
#print axioms Proposals.Seven987.checked
#check Proposals.Seven917.checked
#print axioms Proposals.Seven917.checked
#check Proposals.Seven889.checked
#print axioms Proposals.Seven889.checked
#check Proposals.Seven477.checked
#print axioms Proposals.Seven477.checked
#check Proposals.Seven921.checked
#print axioms Proposals.Seven921.checked
#check Proposals.Seven334.checked
#print axioms Proposals.Seven334.checked
#check Proposals.Seven503.checked
#print axioms Proposals.Seven503.checked
#check Close105.PartSeven09.verified
#print axioms Close105.PartSeven09.verified
#check Proposals.Seven1092.checked
#print axioms Proposals.Seven1092.checked
#check Proposals.Seven265.checked
#print axioms Proposals.Seven265.checked
#check Proposals.Seven227.checked
#print axioms Proposals.Seven227.checked
#check Proposals.Seven893.checked
#print axioms Proposals.Seven893.checked
#check Proposals.Seven296.checked
#print axioms Proposals.Seven296.checked
#check Proposals.Seven1241.checked
#print axioms Proposals.Seven1241.checked
#check Proposals.Seven175.checked
#print axioms Proposals.Seven175.checked
#check Proposals.Seven256.checked
#print axioms Proposals.Seven256.checked
#check Proposals.Seven231.checked
#print axioms Proposals.Seven231.checked
#check Proposals.Seven897.checked
#print axioms Proposals.Seven897.checked
#check Close105.PartSeven10.verified
#print axioms Close105.PartSeven10.verified
#check Proposals.Seven1089.checked
#print axioms Proposals.Seven1089.checked
#check Proposals.Seven965.checked
#print axioms Proposals.Seven965.checked
#check Proposals.Seven482.checked
#print axioms Proposals.Seven482.checked
#check Proposals.Seven255.checked
#print axioms Proposals.Seven255.checked
#check Proposals.Seven916.checked
#print axioms Proposals.Seven916.checked
#check Proposals.Seven1250.checked
#print axioms Proposals.Seven1250.checked
#check Proposals.Seven968.checked
#print axioms Proposals.Seven968.checked
#check Proposals.Seven796.checked
#print axioms Proposals.Seven796.checked
#check Proposals.Seven1248.checked
#print axioms Proposals.Seven1248.checked
#check Proposals.Seven226.checked
#print axioms Proposals.Seven226.checked
#check Close105.PartSeven11.verified
#print axioms Close105.PartSeven11.verified
#check Proposals.Seven234.checked
#print axioms Proposals.Seven234.checked
#check Proposals.Seven307.checked
#print axioms Proposals.Seven307.checked
#check Proposals.Seven1090.checked
#print axioms Proposals.Seven1090.checked
#check Proposals.Seven301.checked
#print axioms Proposals.Seven301.checked
#check Proposals.Seven896.checked
#print axioms Proposals.Seven896.checked
#check Proposals.Seven816.checked
#print axioms Proposals.Seven816.checked
#check Proposals.Seven247.checked
#print axioms Proposals.Seven247.checked
#check Proposals.Seven306.checked
#print axioms Proposals.Seven306.checked
#check Proposals.Seven991.checked
#print axioms Proposals.Seven991.checked
#check Proposals.Seven967.checked
#print axioms Proposals.Seven967.checked
#check Close105.PartSeven12.verified
#print axioms Close105.PartSeven12.verified
#check Proposals.Seven241.checked
#print axioms Proposals.Seven241.checked
#check Proposals.Seven270.checked
#print axioms Proposals.Seven270.checked
#check Proposals.Seven1096.checked
#print axioms Proposals.Seven1096.checked
#check Proposals.Seven1240.checked
#print axioms Proposals.Seven1240.checked
#check Proposals.Seven336.checked
#print axioms Proposals.Seven336.checked
#check Proposals.Seven305.checked
#print axioms Proposals.Seven305.checked
#check Proposals.Seven966.checked
#print axioms Proposals.Seven966.checked
#check Proposals.Seven817.checked
#print axioms Proposals.Seven817.checked
#check Proposals.Seven1091.checked
#print axioms Proposals.Seven1091.checked
#check Proposals.Seven892.checked
#print axioms Proposals.Seven892.checked
#check Close105.PartSeven13.verified
#print axioms Close105.PartSeven13.verified
#check Proposals.Seven1242.checked
#print axioms Proposals.Seven1242.checked
#check Proposals.Seven353.checked
#print axioms Proposals.Seven353.checked
#check Proposals.Seven281.checked
#print axioms Proposals.Seven281.checked
#check Proposals.Seven245.checked
#print axioms Proposals.Seven245.checked
#check Proposals.Seven299.checked
#print axioms Proposals.Seven299.checked
#check Proposals.Seven230.checked
#print axioms Proposals.Seven230.checked
#check Proposals.Seven920.checked
#print axioms Proposals.Seven920.checked
#check Proposals.Seven271.checked
#print axioms Proposals.Seven271.checked
#check Proposals.Seven1238.checked
#print axioms Proposals.Seven1238.checked
#check Proposals.Seven1237.checked
#print axioms Proposals.Seven1237.checked
#check Close105.PartSeven14.verified
#print axioms Close105.PartSeven14.verified
#check Proposals.Seven331.checked
#print axioms Proposals.Seven331.checked
#check Proposals.Seven329.checked
#print axioms Proposals.Seven329.checked
#check Proposals.Seven298.checked
#print axioms Proposals.Seven298.checked
#check Proposals.Seven351.checked
#print axioms Proposals.Seven351.checked
#check Proposals.Seven333.checked
#print axioms Proposals.Seven333.checked
#check Proposals.Seven349.checked
#print axioms Proposals.Seven349.checked
#check Proposals.Seven233.checked
#print axioms Proposals.Seven233.checked
#check Proposals.Seven894.checked
#print axioms Proposals.Seven894.checked
#check Proposals.Seven1022.checked
#print axioms Proposals.Seven1022.checked
#check Proposals.Seven244.checked
#print axioms Proposals.Seven244.checked
#check Close105.PartSeven15.verified
#print axioms Close105.PartSeven15.verified
#check Close105.ClosedRows.verified
#print axioms Close105.ClosedRows.verified
#check Pack104.FiveSet000.core0
#print axioms Pack104.FiveSet000.core0
#check Pack104.FiveSet000.tested0
#print axioms Pack104.FiveSet000.tested0
#check Pack104.FiveSet000.core1
#print axioms Pack104.FiveSet000.core1
#check Pack104.FiveSet000.tested1
#print axioms Pack104.FiveSet000.tested1
#check Pack104.FiveSet000.core2
#print axioms Pack104.FiveSet000.core2
#check Pack104.FiveSet000.tested2
#print axioms Pack104.FiveSet000.tested2
#check Pack104.FiveSet000.core3
#print axioms Pack104.FiveSet000.core3
#check Pack104.FiveSet000.tested3
#print axioms Pack104.FiveSet000.tested3
#check Pack104.FiveSet000.core4
#print axioms Pack104.FiveSet000.core4
#check Pack104.FiveSet000.tested4
#print axioms Pack104.FiveSet000.tested4
#check Pack104.FiveSet000.proved
#print axioms Pack104.FiveSet000.proved
#check Pack104.FiveSet000.verified
#print axioms Pack104.FiveSet000.verified
#check Pack104.FiveSet001.core0
#print axioms Pack104.FiveSet001.core0
#check Pack104.FiveSet001.tested0
#print axioms Pack104.FiveSet001.tested0
#check Pack104.FiveSet001.core1
#print axioms Pack104.FiveSet001.core1
#check Pack104.FiveSet001.tested1
#print axioms Pack104.FiveSet001.tested1
#check Pack104.FiveSet001.core2
#print axioms Pack104.FiveSet001.core2
#check Pack104.FiveSet001.tested2
#print axioms Pack104.FiveSet001.tested2
#check Pack104.FiveSet001.core3
#print axioms Pack104.FiveSet001.core3
#check Pack104.FiveSet001.tested3
#print axioms Pack104.FiveSet001.tested3
#check Pack104.FiveSet001.core4
#print axioms Pack104.FiveSet001.core4
#check Pack104.FiveSet001.tested4
#print axioms Pack104.FiveSet001.tested4
#check Pack104.FiveSet001.proved
#print axioms Pack104.FiveSet001.proved
#check Pack104.FiveSet001.verified
#print axioms Pack104.FiveSet001.verified
#check Pack104.FiveSet002.core0
#print axioms Pack104.FiveSet002.core0
#check Pack104.FiveSet002.tested0
#print axioms Pack104.FiveSet002.tested0
#check Pack104.FiveSet002.core1
#print axioms Pack104.FiveSet002.core1
#check Pack104.FiveSet002.tested1
#print axioms Pack104.FiveSet002.tested1
#check Pack104.FiveSet002.core2
#print axioms Pack104.FiveSet002.core2
#check Pack104.FiveSet002.tested2
#print axioms Pack104.FiveSet002.tested2
#check Pack104.FiveSet002.core3
#print axioms Pack104.FiveSet002.core3
#check Pack104.FiveSet002.tested3
#print axioms Pack104.FiveSet002.tested3
#check Pack104.FiveSet002.core4
#print axioms Pack104.FiveSet002.core4
#check Pack104.FiveSet002.tested4
#print axioms Pack104.FiveSet002.tested4
#check Pack104.FiveSet002.proved
#print axioms Pack104.FiveSet002.proved
#check Pack104.FiveSet002.verified
#print axioms Pack104.FiveSet002.verified
#check Pack104.FiveSet003.core0
#print axioms Pack104.FiveSet003.core0
#check Pack104.FiveSet003.tested0
#print axioms Pack104.FiveSet003.tested0
#check Pack104.FiveSet003.core1
#print axioms Pack104.FiveSet003.core1
#check Pack104.FiveSet003.tested1
#print axioms Pack104.FiveSet003.tested1
#check Pack104.FiveSet003.core2
#print axioms Pack104.FiveSet003.core2
#check Pack104.FiveSet003.tested2
#print axioms Pack104.FiveSet003.tested2
#check Pack104.FiveSet003.core3
#print axioms Pack104.FiveSet003.core3
#check Pack104.FiveSet003.tested3
#print axioms Pack104.FiveSet003.tested3
#check Pack104.FiveSet003.core4
#print axioms Pack104.FiveSet003.core4
#check Pack104.FiveSet003.tested4
#print axioms Pack104.FiveSet003.tested4
#check Pack104.FiveSet003.proved
#print axioms Pack104.FiveSet003.proved
#check Pack104.FiveSet003.verified
#print axioms Pack104.FiveSet003.verified
#check Pack104.FiveSet004.core0
#print axioms Pack104.FiveSet004.core0
#check Pack104.FiveSet004.tested0
#print axioms Pack104.FiveSet004.tested0
#check Pack104.FiveSet004.core1
#print axioms Pack104.FiveSet004.core1
#check Pack104.FiveSet004.tested1
#print axioms Pack104.FiveSet004.tested1
#check Pack104.FiveSet004.core2
#print axioms Pack104.FiveSet004.core2
#check Pack104.FiveSet004.tested2
#print axioms Pack104.FiveSet004.tested2
#check Pack104.FiveSet004.core3
#print axioms Pack104.FiveSet004.core3
#check Pack104.FiveSet004.tested3
#print axioms Pack104.FiveSet004.tested3
#check Pack104.FiveSet004.core4
#print axioms Pack104.FiveSet004.core4
#check Pack104.FiveSet004.tested4
#print axioms Pack104.FiveSet004.tested4
#check Pack104.FiveSet004.proved
#print axioms Pack104.FiveSet004.proved
#check Pack104.FiveSet004.verified
#print axioms Pack104.FiveSet004.verified
#check Pack104.FiveSet005.core0
#print axioms Pack104.FiveSet005.core0
#check Pack104.FiveSet005.tested0
#print axioms Pack104.FiveSet005.tested0
#check Pack104.FiveSet005.core1
#print axioms Pack104.FiveSet005.core1
#check Pack104.FiveSet005.tested1
#print axioms Pack104.FiveSet005.tested1
#check Pack104.FiveSet005.core2
#print axioms Pack104.FiveSet005.core2
#check Pack104.FiveSet005.tested2
#print axioms Pack104.FiveSet005.tested2
#check Pack104.FiveSet005.core3
#print axioms Pack104.FiveSet005.core3
#check Pack104.FiveSet005.tested3
#print axioms Pack104.FiveSet005.tested3
#check Pack104.FiveSet005.core4
#print axioms Pack104.FiveSet005.core4
#check Pack104.FiveSet005.tested4
#print axioms Pack104.FiveSet005.tested4
#check Pack104.FiveSet005.proved
#print axioms Pack104.FiveSet005.proved
#check Pack104.FiveSet005.verified
#print axioms Pack104.FiveSet005.verified
#check Pack104.FiveSet006.core0
#print axioms Pack104.FiveSet006.core0
#check Pack104.FiveSet006.tested0
#print axioms Pack104.FiveSet006.tested0
#check Pack104.FiveSet006.core1
#print axioms Pack104.FiveSet006.core1
#check Pack104.FiveSet006.tested1
#print axioms Pack104.FiveSet006.tested1
#check Pack104.FiveSet006.core2
#print axioms Pack104.FiveSet006.core2
#check Pack104.FiveSet006.tested2
#print axioms Pack104.FiveSet006.tested2
#check Pack104.FiveSet006.core3
#print axioms Pack104.FiveSet006.core3
#check Pack104.FiveSet006.tested3
#print axioms Pack104.FiveSet006.tested3
#check Pack104.FiveSet006.core4
#print axioms Pack104.FiveSet006.core4
#check Pack104.FiveSet006.tested4
#print axioms Pack104.FiveSet006.tested4
#check Pack104.FiveSet006.proved
#print axioms Pack104.FiveSet006.proved
#check Pack104.FiveSet006.verified
#print axioms Pack104.FiveSet006.verified
#check Pack104.FiveSet007.core0
#print axioms Pack104.FiveSet007.core0
#check Pack104.FiveSet007.tested0
#print axioms Pack104.FiveSet007.tested0
#check Pack104.FiveSet007.core1
#print axioms Pack104.FiveSet007.core1
#check Pack104.FiveSet007.tested1
#print axioms Pack104.FiveSet007.tested1
#check Pack104.FiveSet007.core2
#print axioms Pack104.FiveSet007.core2
#check Pack104.FiveSet007.tested2
#print axioms Pack104.FiveSet007.tested2
#check Pack104.FiveSet007.core3
#print axioms Pack104.FiveSet007.core3
#check Pack104.FiveSet007.tested3
#print axioms Pack104.FiveSet007.tested3
#check Pack104.FiveSet007.core4
#print axioms Pack104.FiveSet007.core4
#check Pack104.FiveSet007.tested4
#print axioms Pack104.FiveSet007.tested4
#check Pack104.FiveSet007.proved
#print axioms Pack104.FiveSet007.proved
#check Pack104.FiveSet007.verified
#print axioms Pack104.FiveSet007.verified
#check Pack104.FiveSet008.core0
#print axioms Pack104.FiveSet008.core0
#check Pack104.FiveSet008.tested0
#print axioms Pack104.FiveSet008.tested0
#check Pack104.FiveSet008.core1
#print axioms Pack104.FiveSet008.core1
#check Pack104.FiveSet008.tested1
#print axioms Pack104.FiveSet008.tested1
#check Pack104.FiveSet008.core2
#print axioms Pack104.FiveSet008.core2
#check Pack104.FiveSet008.tested2
#print axioms Pack104.FiveSet008.tested2
#check Pack104.FiveSet008.core3
#print axioms Pack104.FiveSet008.core3
#check Pack104.FiveSet008.tested3
#print axioms Pack104.FiveSet008.tested3
#check Pack104.FiveSet008.core4
#print axioms Pack104.FiveSet008.core4
#check Pack104.FiveSet008.tested4
#print axioms Pack104.FiveSet008.tested4
#check Pack104.FiveSet008.proved
#print axioms Pack104.FiveSet008.proved
#check Pack104.FiveSet008.verified
#print axioms Pack104.FiveSet008.verified
#check Pack104.FiveSet009.core0
#print axioms Pack104.FiveSet009.core0
#check Pack104.FiveSet009.tested0
#print axioms Pack104.FiveSet009.tested0
#check Pack104.FiveSet009.core1
#print axioms Pack104.FiveSet009.core1
#check Pack104.FiveSet009.tested1
#print axioms Pack104.FiveSet009.tested1
#check Pack104.FiveSet009.core2
#print axioms Pack104.FiveSet009.core2
#check Pack104.FiveSet009.tested2
#print axioms Pack104.FiveSet009.tested2
#check Pack104.FiveSet009.core3
#print axioms Pack104.FiveSet009.core3
#check Pack104.FiveSet009.tested3
#print axioms Pack104.FiveSet009.tested3
#check Pack104.FiveSet009.core4
#print axioms Pack104.FiveSet009.core4
#check Pack104.FiveSet009.tested4
#print axioms Pack104.FiveSet009.tested4
#check Pack104.FiveSet009.proved
#print axioms Pack104.FiveSet009.proved
#check Pack104.FiveSet009.verified
#print axioms Pack104.FiveSet009.verified
#check Pack104.FiveSet010.core0
#print axioms Pack104.FiveSet010.core0
#check Pack104.FiveSet010.tested0
#print axioms Pack104.FiveSet010.tested0
#check Pack104.FiveSet010.core1
#print axioms Pack104.FiveSet010.core1
#check Pack104.FiveSet010.tested1
#print axioms Pack104.FiveSet010.tested1
#check Pack104.FiveSet010.core2
#print axioms Pack104.FiveSet010.core2
#check Pack104.FiveSet010.tested2
#print axioms Pack104.FiveSet010.tested2
#check Pack104.FiveSet010.core3
#print axioms Pack104.FiveSet010.core3
#check Pack104.FiveSet010.tested3
#print axioms Pack104.FiveSet010.tested3
#check Pack104.FiveSet010.core4
#print axioms Pack104.FiveSet010.core4
#check Pack104.FiveSet010.tested4
#print axioms Pack104.FiveSet010.tested4
#check Pack104.FiveSet010.proved
#print axioms Pack104.FiveSet010.proved
#check Pack104.FiveSet010.verified
#print axioms Pack104.FiveSet010.verified
#check Close105.PartFive00.verified
#print axioms Close105.PartFive00.verified
#check Pack104.FiveSet011.core0
#print axioms Pack104.FiveSet011.core0
#check Pack104.FiveSet011.tested0
#print axioms Pack104.FiveSet011.tested0
#check Pack104.FiveSet011.core1
#print axioms Pack104.FiveSet011.core1
#check Pack104.FiveSet011.tested1
#print axioms Pack104.FiveSet011.tested1
#check Pack104.FiveSet011.core2
#print axioms Pack104.FiveSet011.core2
#check Pack104.FiveSet011.tested2
#print axioms Pack104.FiveSet011.tested2
#check Pack104.FiveSet011.core3
#print axioms Pack104.FiveSet011.core3
#check Pack104.FiveSet011.tested3
#print axioms Pack104.FiveSet011.tested3
#check Pack104.FiveSet011.core4
#print axioms Pack104.FiveSet011.core4
#check Pack104.FiveSet011.tested4
#print axioms Pack104.FiveSet011.tested4
#check Pack104.FiveSet011.proved
#print axioms Pack104.FiveSet011.proved
#check Pack104.FiveSet011.verified
#print axioms Pack104.FiveSet011.verified
#check Pack104.FiveSet012.core0
#print axioms Pack104.FiveSet012.core0
#check Pack104.FiveSet012.tested0
#print axioms Pack104.FiveSet012.tested0
#check Pack104.FiveSet012.core1
#print axioms Pack104.FiveSet012.core1
#check Pack104.FiveSet012.tested1
#print axioms Pack104.FiveSet012.tested1
#check Pack104.FiveSet012.core2
#print axioms Pack104.FiveSet012.core2
#check Pack104.FiveSet012.tested2
#print axioms Pack104.FiveSet012.tested2
#check Pack104.FiveSet012.core3
#print axioms Pack104.FiveSet012.core3
#check Pack104.FiveSet012.tested3
#print axioms Pack104.FiveSet012.tested3
#check Pack104.FiveSet012.core4
#print axioms Pack104.FiveSet012.core4
#check Pack104.FiveSet012.tested4
#print axioms Pack104.FiveSet012.tested4
#check Pack104.FiveSet012.proved
#print axioms Pack104.FiveSet012.proved
#check Pack104.FiveSet012.verified
#print axioms Pack104.FiveSet012.verified
#check Pack104.FiveSet013.core0
#print axioms Pack104.FiveSet013.core0
#check Pack104.FiveSet013.tested0
#print axioms Pack104.FiveSet013.tested0
#check Pack104.FiveSet013.core1
#print axioms Pack104.FiveSet013.core1
#check Pack104.FiveSet013.tested1
#print axioms Pack104.FiveSet013.tested1
#check Pack104.FiveSet013.core2
#print axioms Pack104.FiveSet013.core2
#check Pack104.FiveSet013.tested2
#print axioms Pack104.FiveSet013.tested2
#check Pack104.FiveSet013.core3
#print axioms Pack104.FiveSet013.core3
#check Pack104.FiveSet013.tested3
#print axioms Pack104.FiveSet013.tested3
#check Pack104.FiveSet013.core4
#print axioms Pack104.FiveSet013.core4
#check Pack104.FiveSet013.tested4
#print axioms Pack104.FiveSet013.tested4
#check Pack104.FiveSet013.proved
#print axioms Pack104.FiveSet013.proved
#check Pack104.FiveSet013.verified
#print axioms Pack104.FiveSet013.verified
#check Pack104.FiveSet014.core0
#print axioms Pack104.FiveSet014.core0
#check Pack104.FiveSet014.tested0
#print axioms Pack104.FiveSet014.tested0
#check Pack104.FiveSet014.core1
#print axioms Pack104.FiveSet014.core1
#check Pack104.FiveSet014.tested1
#print axioms Pack104.FiveSet014.tested1
#check Pack104.FiveSet014.core2
#print axioms Pack104.FiveSet014.core2
#check Pack104.FiveSet014.tested2
#print axioms Pack104.FiveSet014.tested2
#check Pack104.FiveSet014.core3
#print axioms Pack104.FiveSet014.core3
#check Pack104.FiveSet014.tested3
#print axioms Pack104.FiveSet014.tested3
#check Pack104.FiveSet014.core4
#print axioms Pack104.FiveSet014.core4
#check Pack104.FiveSet014.tested4
#print axioms Pack104.FiveSet014.tested4
#check Pack104.FiveSet014.proved
#print axioms Pack104.FiveSet014.proved
#check Pack104.FiveSet014.verified
#print axioms Pack104.FiveSet014.verified
#check Pack104.FiveSet015.core0
#print axioms Pack104.FiveSet015.core0
#check Pack104.FiveSet015.tested0
#print axioms Pack104.FiveSet015.tested0
#check Pack104.FiveSet015.core1
#print axioms Pack104.FiveSet015.core1
#check Pack104.FiveSet015.tested1
#print axioms Pack104.FiveSet015.tested1
#check Pack104.FiveSet015.core2
#print axioms Pack104.FiveSet015.core2
#check Pack104.FiveSet015.tested2
#print axioms Pack104.FiveSet015.tested2
#check Pack104.FiveSet015.core3
#print axioms Pack104.FiveSet015.core3
#check Pack104.FiveSet015.tested3
#print axioms Pack104.FiveSet015.tested3
#check Pack104.FiveSet015.core4
#print axioms Pack104.FiveSet015.core4
#check Pack104.FiveSet015.tested4
#print axioms Pack104.FiveSet015.tested4
#check Pack104.FiveSet015.proved
#print axioms Pack104.FiveSet015.proved
#check Pack104.FiveSet015.verified
#print axioms Pack104.FiveSet015.verified
#check Pack104.FiveSet016.core0
#print axioms Pack104.FiveSet016.core0
#check Pack104.FiveSet016.tested0
#print axioms Pack104.FiveSet016.tested0
#check Pack104.FiveSet016.core1
#print axioms Pack104.FiveSet016.core1
#check Pack104.FiveSet016.tested1
#print axioms Pack104.FiveSet016.tested1
#check Pack104.FiveSet016.core2
#print axioms Pack104.FiveSet016.core2
#check Pack104.FiveSet016.tested2
#print axioms Pack104.FiveSet016.tested2
#check Pack104.FiveSet016.core3
#print axioms Pack104.FiveSet016.core3
#check Pack104.FiveSet016.tested3
#print axioms Pack104.FiveSet016.tested3
#check Pack104.FiveSet016.core4
#print axioms Pack104.FiveSet016.core4
#check Pack104.FiveSet016.tested4
#print axioms Pack104.FiveSet016.tested4
#check Pack104.FiveSet016.proved
#print axioms Pack104.FiveSet016.proved
#check Pack104.FiveSet016.verified
#print axioms Pack104.FiveSet016.verified
#check Pack104.FiveSet017.core0
#print axioms Pack104.FiveSet017.core0
#check Pack104.FiveSet017.tested0
#print axioms Pack104.FiveSet017.tested0
#check Pack104.FiveSet017.core1
#print axioms Pack104.FiveSet017.core1
#check Pack104.FiveSet017.tested1
#print axioms Pack104.FiveSet017.tested1
#check Pack104.FiveSet017.core2
#print axioms Pack104.FiveSet017.core2
#check Pack104.FiveSet017.tested2
#print axioms Pack104.FiveSet017.tested2
#check Pack104.FiveSet017.core3
#print axioms Pack104.FiveSet017.core3
#check Pack104.FiveSet017.tested3
#print axioms Pack104.FiveSet017.tested3
#check Pack104.FiveSet017.core4
#print axioms Pack104.FiveSet017.core4
#check Pack104.FiveSet017.tested4
#print axioms Pack104.FiveSet017.tested4
#check Pack104.FiveSet017.proved
#print axioms Pack104.FiveSet017.proved
#check Pack104.FiveSet017.verified
#print axioms Pack104.FiveSet017.verified
#check Pack104.FiveSet018.core0
#print axioms Pack104.FiveSet018.core0
#check Pack104.FiveSet018.tested0
#print axioms Pack104.FiveSet018.tested0
#check Pack104.FiveSet018.core1
#print axioms Pack104.FiveSet018.core1
#check Pack104.FiveSet018.tested1
#print axioms Pack104.FiveSet018.tested1
#check Pack104.FiveSet018.core2
#print axioms Pack104.FiveSet018.core2
#check Pack104.FiveSet018.tested2
#print axioms Pack104.FiveSet018.tested2
#check Pack104.FiveSet018.core3
#print axioms Pack104.FiveSet018.core3
#check Pack104.FiveSet018.tested3
#print axioms Pack104.FiveSet018.tested3
#check Pack104.FiveSet018.core4
#print axioms Pack104.FiveSet018.core4
#check Pack104.FiveSet018.tested4
#print axioms Pack104.FiveSet018.tested4
#check Pack104.FiveSet018.proved
#print axioms Pack104.FiveSet018.proved
#check Pack104.FiveSet018.verified
#print axioms Pack104.FiveSet018.verified
#check Pack104.FiveSet019.core0
#print axioms Pack104.FiveSet019.core0
#check Pack104.FiveSet019.tested0
#print axioms Pack104.FiveSet019.tested0
#check Pack104.FiveSet019.core1
#print axioms Pack104.FiveSet019.core1
#check Pack104.FiveSet019.tested1
#print axioms Pack104.FiveSet019.tested1
#check Pack104.FiveSet019.core2
#print axioms Pack104.FiveSet019.core2
#check Pack104.FiveSet019.tested2
#print axioms Pack104.FiveSet019.tested2
#check Pack104.FiveSet019.core3
#print axioms Pack104.FiveSet019.core3
#check Pack104.FiveSet019.tested3
#print axioms Pack104.FiveSet019.tested3
#check Pack104.FiveSet019.core4
#print axioms Pack104.FiveSet019.core4
#check Pack104.FiveSet019.tested4
#print axioms Pack104.FiveSet019.tested4
#check Pack104.FiveSet019.proved
#print axioms Pack104.FiveSet019.proved
#check Pack104.FiveSet019.verified
#print axioms Pack104.FiveSet019.verified
#check Pack104.FiveSet020.core0
#print axioms Pack104.FiveSet020.core0
#check Pack104.FiveSet020.tested0
#print axioms Pack104.FiveSet020.tested0
#check Pack104.FiveSet020.core1
#print axioms Pack104.FiveSet020.core1
#check Pack104.FiveSet020.tested1
#print axioms Pack104.FiveSet020.tested1
#check Pack104.FiveSet020.core2
#print axioms Pack104.FiveSet020.core2
#check Pack104.FiveSet020.tested2
#print axioms Pack104.FiveSet020.tested2
#check Pack104.FiveSet020.core3
#print axioms Pack104.FiveSet020.core3
#check Pack104.FiveSet020.tested3
#print axioms Pack104.FiveSet020.tested3
#check Pack104.FiveSet020.core4
#print axioms Pack104.FiveSet020.core4
#check Pack104.FiveSet020.tested4
#print axioms Pack104.FiveSet020.tested4
#check Pack104.FiveSet020.proved
#print axioms Pack104.FiveSet020.proved
#check Pack104.FiveSet020.verified
#print axioms Pack104.FiveSet020.verified
#check Pack104.FiveSet021.core0
#print axioms Pack104.FiveSet021.core0
#check Pack104.FiveSet021.tested0
#print axioms Pack104.FiveSet021.tested0
#check Pack104.FiveSet021.core1
#print axioms Pack104.FiveSet021.core1
#check Pack104.FiveSet021.tested1
#print axioms Pack104.FiveSet021.tested1
#check Pack104.FiveSet021.core2
#print axioms Pack104.FiveSet021.core2
#check Pack104.FiveSet021.tested2
#print axioms Pack104.FiveSet021.tested2
#check Pack104.FiveSet021.core3
#print axioms Pack104.FiveSet021.core3
#check Pack104.FiveSet021.tested3
#print axioms Pack104.FiveSet021.tested3
#check Pack104.FiveSet021.core4
#print axioms Pack104.FiveSet021.core4
#check Pack104.FiveSet021.tested4
#print axioms Pack104.FiveSet021.tested4
#check Pack104.FiveSet021.proved
#print axioms Pack104.FiveSet021.proved
#check Pack104.FiveSet021.verified
#print axioms Pack104.FiveSet021.verified
#check Close105.PartFive01.verified
#print axioms Close105.PartFive01.verified
#check Pack104.FiveSet022.core0
#print axioms Pack104.FiveSet022.core0
#check Pack104.FiveSet022.tested0
#print axioms Pack104.FiveSet022.tested0
#check Pack104.FiveSet022.core1
#print axioms Pack104.FiveSet022.core1
#check Pack104.FiveSet022.tested1
#print axioms Pack104.FiveSet022.tested1
#check Pack104.FiveSet022.core2
#print axioms Pack104.FiveSet022.core2
#check Pack104.FiveSet022.tested2
#print axioms Pack104.FiveSet022.tested2
#check Pack104.FiveSet022.core3
#print axioms Pack104.FiveSet022.core3
#check Pack104.FiveSet022.tested3
#print axioms Pack104.FiveSet022.tested3
#check Pack104.FiveSet022.core4
#print axioms Pack104.FiveSet022.core4
#check Pack104.FiveSet022.tested4
#print axioms Pack104.FiveSet022.tested4
#check Pack104.FiveSet022.proved
#print axioms Pack104.FiveSet022.proved
#check Pack104.FiveSet022.verified
#print axioms Pack104.FiveSet022.verified
#check Pack104.FiveSet023.core0
#print axioms Pack104.FiveSet023.core0
#check Pack104.FiveSet023.tested0
#print axioms Pack104.FiveSet023.tested0
#check Pack104.FiveSet023.core1
#print axioms Pack104.FiveSet023.core1
#check Pack104.FiveSet023.tested1
#print axioms Pack104.FiveSet023.tested1
#check Pack104.FiveSet023.core2
#print axioms Pack104.FiveSet023.core2
#check Pack104.FiveSet023.tested2
#print axioms Pack104.FiveSet023.tested2
#check Pack104.FiveSet023.core3
#print axioms Pack104.FiveSet023.core3
#check Pack104.FiveSet023.tested3
#print axioms Pack104.FiveSet023.tested3
#check Pack104.FiveSet023.core4
#print axioms Pack104.FiveSet023.core4
#check Pack104.FiveSet023.tested4
#print axioms Pack104.FiveSet023.tested4
#check Pack104.FiveSet023.proved
#print axioms Pack104.FiveSet023.proved
#check Pack104.FiveSet023.verified
#print axioms Pack104.FiveSet023.verified
#check Pack104.FiveSet024.core0
#print axioms Pack104.FiveSet024.core0
#check Pack104.FiveSet024.tested0
#print axioms Pack104.FiveSet024.tested0
#check Pack104.FiveSet024.core1
#print axioms Pack104.FiveSet024.core1
#check Pack104.FiveSet024.tested1
#print axioms Pack104.FiveSet024.tested1
#check Pack104.FiveSet024.core2
#print axioms Pack104.FiveSet024.core2
#check Pack104.FiveSet024.tested2
#print axioms Pack104.FiveSet024.tested2
#check Pack104.FiveSet024.core3
#print axioms Pack104.FiveSet024.core3
#check Pack104.FiveSet024.tested3
#print axioms Pack104.FiveSet024.tested3
#check Pack104.FiveSet024.core4
#print axioms Pack104.FiveSet024.core4
#check Pack104.FiveSet024.tested4
#print axioms Pack104.FiveSet024.tested4
#check Pack104.FiveSet024.proved
#print axioms Pack104.FiveSet024.proved
#check Pack104.FiveSet024.verified
#print axioms Pack104.FiveSet024.verified
#check Pack104.FiveSet025.core0
#print axioms Pack104.FiveSet025.core0
#check Pack104.FiveSet025.tested0
#print axioms Pack104.FiveSet025.tested0
#check Pack104.FiveSet025.core1
#print axioms Pack104.FiveSet025.core1
#check Pack104.FiveSet025.tested1
#print axioms Pack104.FiveSet025.tested1
#check Pack104.FiveSet025.core2
#print axioms Pack104.FiveSet025.core2
#check Pack104.FiveSet025.tested2
#print axioms Pack104.FiveSet025.tested2
#check Pack104.FiveSet025.core3
#print axioms Pack104.FiveSet025.core3
#check Pack104.FiveSet025.tested3
#print axioms Pack104.FiveSet025.tested3
#check Pack104.FiveSet025.core4
#print axioms Pack104.FiveSet025.core4
#check Pack104.FiveSet025.tested4
#print axioms Pack104.FiveSet025.tested4
#check Pack104.FiveSet025.proved
#print axioms Pack104.FiveSet025.proved
#check Pack104.FiveSet025.verified
#print axioms Pack104.FiveSet025.verified
#check Pack104.FiveSet026.core0
#print axioms Pack104.FiveSet026.core0
#check Pack104.FiveSet026.tested0
#print axioms Pack104.FiveSet026.tested0
#check Pack104.FiveSet026.core1
#print axioms Pack104.FiveSet026.core1
#check Pack104.FiveSet026.tested1
#print axioms Pack104.FiveSet026.tested1
#check Pack104.FiveSet026.core2
#print axioms Pack104.FiveSet026.core2
#check Pack104.FiveSet026.tested2
#print axioms Pack104.FiveSet026.tested2
#check Pack104.FiveSet026.core3
#print axioms Pack104.FiveSet026.core3
#check Pack104.FiveSet026.tested3
#print axioms Pack104.FiveSet026.tested3
#check Pack104.FiveSet026.core4
#print axioms Pack104.FiveSet026.core4
#check Pack104.FiveSet026.tested4
#print axioms Pack104.FiveSet026.tested4
#check Pack104.FiveSet026.proved
#print axioms Pack104.FiveSet026.proved
#check Pack104.FiveSet026.verified
#print axioms Pack104.FiveSet026.verified
#check Pack104.FiveSet027.core0
#print axioms Pack104.FiveSet027.core0
#check Pack104.FiveSet027.tested0
#print axioms Pack104.FiveSet027.tested0
#check Pack104.FiveSet027.core1
#print axioms Pack104.FiveSet027.core1
#check Pack104.FiveSet027.tested1
#print axioms Pack104.FiveSet027.tested1
#check Pack104.FiveSet027.core2
#print axioms Pack104.FiveSet027.core2
#check Pack104.FiveSet027.tested2
#print axioms Pack104.FiveSet027.tested2
#check Pack104.FiveSet027.core3
#print axioms Pack104.FiveSet027.core3
#check Pack104.FiveSet027.tested3
#print axioms Pack104.FiveSet027.tested3
#check Pack104.FiveSet027.core4
#print axioms Pack104.FiveSet027.core4
#check Pack104.FiveSet027.tested4
#print axioms Pack104.FiveSet027.tested4
#check Pack104.FiveSet027.proved
#print axioms Pack104.FiveSet027.proved
#check Pack104.FiveSet027.verified
#print axioms Pack104.FiveSet027.verified
#check Pack104.FiveSet028.core0
#print axioms Pack104.FiveSet028.core0
#check Pack104.FiveSet028.tested0
#print axioms Pack104.FiveSet028.tested0
#check Pack104.FiveSet028.core1
#print axioms Pack104.FiveSet028.core1
#check Pack104.FiveSet028.tested1
#print axioms Pack104.FiveSet028.tested1
#check Pack104.FiveSet028.core2
#print axioms Pack104.FiveSet028.core2
#check Pack104.FiveSet028.tested2
#print axioms Pack104.FiveSet028.tested2
#check Pack104.FiveSet028.core3
#print axioms Pack104.FiveSet028.core3
#check Pack104.FiveSet028.tested3
#print axioms Pack104.FiveSet028.tested3
#check Pack104.FiveSet028.core4
#print axioms Pack104.FiveSet028.core4
#check Pack104.FiveSet028.tested4
#print axioms Pack104.FiveSet028.tested4
#check Pack104.FiveSet028.proved
#print axioms Pack104.FiveSet028.proved
#check Pack104.FiveSet028.verified
#print axioms Pack104.FiveSet028.verified
#check Pack104.FiveSet029.core0
#print axioms Pack104.FiveSet029.core0
#check Pack104.FiveSet029.tested0
#print axioms Pack104.FiveSet029.tested0
#check Pack104.FiveSet029.core1
#print axioms Pack104.FiveSet029.core1
#check Pack104.FiveSet029.tested1
#print axioms Pack104.FiveSet029.tested1
#check Pack104.FiveSet029.core2
#print axioms Pack104.FiveSet029.core2
#check Pack104.FiveSet029.tested2
#print axioms Pack104.FiveSet029.tested2
#check Pack104.FiveSet029.core3
#print axioms Pack104.FiveSet029.core3
#check Pack104.FiveSet029.tested3
#print axioms Pack104.FiveSet029.tested3
#check Pack104.FiveSet029.core4
#print axioms Pack104.FiveSet029.core4
#check Pack104.FiveSet029.tested4
#print axioms Pack104.FiveSet029.tested4
#check Pack104.FiveSet029.proved
#print axioms Pack104.FiveSet029.proved
#check Pack104.FiveSet029.verified
#print axioms Pack104.FiveSet029.verified
#check Pack104.FiveSet030.core0
#print axioms Pack104.FiveSet030.core0
#check Pack104.FiveSet030.tested0
#print axioms Pack104.FiveSet030.tested0
#check Pack104.FiveSet030.core1
#print axioms Pack104.FiveSet030.core1
#check Pack104.FiveSet030.tested1
#print axioms Pack104.FiveSet030.tested1
#check Pack104.FiveSet030.core2
#print axioms Pack104.FiveSet030.core2
#check Pack104.FiveSet030.tested2
#print axioms Pack104.FiveSet030.tested2
#check Pack104.FiveSet030.core3
#print axioms Pack104.FiveSet030.core3
#check Pack104.FiveSet030.tested3
#print axioms Pack104.FiveSet030.tested3
#check Pack104.FiveSet030.core4
#print axioms Pack104.FiveSet030.core4
#check Pack104.FiveSet030.tested4
#print axioms Pack104.FiveSet030.tested4
#check Pack104.FiveSet030.proved
#print axioms Pack104.FiveSet030.proved
#check Pack104.FiveSet030.verified
#print axioms Pack104.FiveSet030.verified
#check Pack104.FiveSet031.core0
#print axioms Pack104.FiveSet031.core0
#check Pack104.FiveSet031.tested0
#print axioms Pack104.FiveSet031.tested0
#check Pack104.FiveSet031.core1
#print axioms Pack104.FiveSet031.core1
#check Pack104.FiveSet031.tested1
#print axioms Pack104.FiveSet031.tested1
#check Pack104.FiveSet031.core2
#print axioms Pack104.FiveSet031.core2
#check Pack104.FiveSet031.tested2
#print axioms Pack104.FiveSet031.tested2
#check Pack104.FiveSet031.core3
#print axioms Pack104.FiveSet031.core3
#check Pack104.FiveSet031.tested3
#print axioms Pack104.FiveSet031.tested3
#check Pack104.FiveSet031.core4
#print axioms Pack104.FiveSet031.core4
#check Pack104.FiveSet031.tested4
#print axioms Pack104.FiveSet031.tested4
#check Pack104.FiveSet031.proved
#print axioms Pack104.FiveSet031.proved
#check Pack104.FiveSet031.verified
#print axioms Pack104.FiveSet031.verified
#check Pack104.FiveSet032.core0
#print axioms Pack104.FiveSet032.core0
#check Pack104.FiveSet032.tested0
#print axioms Pack104.FiveSet032.tested0
#check Pack104.FiveSet032.core1
#print axioms Pack104.FiveSet032.core1
#check Pack104.FiveSet032.tested1
#print axioms Pack104.FiveSet032.tested1
#check Pack104.FiveSet032.core2
#print axioms Pack104.FiveSet032.core2
#check Pack104.FiveSet032.tested2
#print axioms Pack104.FiveSet032.tested2
#check Pack104.FiveSet032.core3
#print axioms Pack104.FiveSet032.core3
#check Pack104.FiveSet032.tested3
#print axioms Pack104.FiveSet032.tested3
#check Pack104.FiveSet032.core4
#print axioms Pack104.FiveSet032.core4
#check Pack104.FiveSet032.tested4
#print axioms Pack104.FiveSet032.tested4
#check Pack104.FiveSet032.proved
#print axioms Pack104.FiveSet032.proved
#check Pack104.FiveSet032.verified
#print axioms Pack104.FiveSet032.verified
#check Close105.PartFive02.verified
#print axioms Close105.PartFive02.verified
#check Pack104.FiveSet033.core0
#print axioms Pack104.FiveSet033.core0
#check Pack104.FiveSet033.tested0
#print axioms Pack104.FiveSet033.tested0
#check Pack104.FiveSet033.core1
#print axioms Pack104.FiveSet033.core1
#check Pack104.FiveSet033.tested1
#print axioms Pack104.FiveSet033.tested1
#check Pack104.FiveSet033.core2
#print axioms Pack104.FiveSet033.core2
#check Pack104.FiveSet033.tested2
#print axioms Pack104.FiveSet033.tested2
#check Pack104.FiveSet033.core3
#print axioms Pack104.FiveSet033.core3
#check Pack104.FiveSet033.tested3
#print axioms Pack104.FiveSet033.tested3
#check Pack104.FiveSet033.core4
#print axioms Pack104.FiveSet033.core4
#check Pack104.FiveSet033.tested4
#print axioms Pack104.FiveSet033.tested4
#check Pack104.FiveSet033.proved
#print axioms Pack104.FiveSet033.proved
#check Pack104.FiveSet033.verified
#print axioms Pack104.FiveSet033.verified
#check Pack104.FiveSet034.core0
#print axioms Pack104.FiveSet034.core0
#check Pack104.FiveSet034.tested0
#print axioms Pack104.FiveSet034.tested0
#check Pack104.FiveSet034.core1
#print axioms Pack104.FiveSet034.core1
#check Pack104.FiveSet034.tested1
#print axioms Pack104.FiveSet034.tested1
#check Pack104.FiveSet034.core2
#print axioms Pack104.FiveSet034.core2
#check Pack104.FiveSet034.tested2
#print axioms Pack104.FiveSet034.tested2
#check Pack104.FiveSet034.core3
#print axioms Pack104.FiveSet034.core3
#check Pack104.FiveSet034.tested3
#print axioms Pack104.FiveSet034.tested3
#check Pack104.FiveSet034.core4
#print axioms Pack104.FiveSet034.core4
#check Pack104.FiveSet034.tested4
#print axioms Pack104.FiveSet034.tested4
#check Pack104.FiveSet034.proved
#print axioms Pack104.FiveSet034.proved
#check Pack104.FiveSet034.verified
#print axioms Pack104.FiveSet034.verified
#check Pack104.FiveSet035.core0
#print axioms Pack104.FiveSet035.core0
#check Pack104.FiveSet035.tested0
#print axioms Pack104.FiveSet035.tested0
#check Pack104.FiveSet035.core1
#print axioms Pack104.FiveSet035.core1
#check Pack104.FiveSet035.tested1
#print axioms Pack104.FiveSet035.tested1
#check Pack104.FiveSet035.core2
#print axioms Pack104.FiveSet035.core2
#check Pack104.FiveSet035.tested2
#print axioms Pack104.FiveSet035.tested2
#check Pack104.FiveSet035.core3
#print axioms Pack104.FiveSet035.core3
#check Pack104.FiveSet035.tested3
#print axioms Pack104.FiveSet035.tested3
#check Pack104.FiveSet035.core4
#print axioms Pack104.FiveSet035.core4
#check Pack104.FiveSet035.tested4
#print axioms Pack104.FiveSet035.tested4
#check Pack104.FiveSet035.proved
#print axioms Pack104.FiveSet035.proved
#check Pack104.FiveSet035.verified
#print axioms Pack104.FiveSet035.verified
#check Pack104.FiveSet036.core0
#print axioms Pack104.FiveSet036.core0
#check Pack104.FiveSet036.tested0
#print axioms Pack104.FiveSet036.tested0
#check Pack104.FiveSet036.core1
#print axioms Pack104.FiveSet036.core1
#check Pack104.FiveSet036.tested1
#print axioms Pack104.FiveSet036.tested1
#check Pack104.FiveSet036.core2
#print axioms Pack104.FiveSet036.core2
#check Pack104.FiveSet036.tested2
#print axioms Pack104.FiveSet036.tested2
#check Pack104.FiveSet036.core3
#print axioms Pack104.FiveSet036.core3
#check Pack104.FiveSet036.tested3
#print axioms Pack104.FiveSet036.tested3
#check Pack104.FiveSet036.core4
#print axioms Pack104.FiveSet036.core4
#check Pack104.FiveSet036.tested4
#print axioms Pack104.FiveSet036.tested4
#check Pack104.FiveSet036.proved
#print axioms Pack104.FiveSet036.proved
#check Pack104.FiveSet036.verified
#print axioms Pack104.FiveSet036.verified
#check Pack104.FiveSet037.core0
#print axioms Pack104.FiveSet037.core0
#check Pack104.FiveSet037.tested0
#print axioms Pack104.FiveSet037.tested0
#check Pack104.FiveSet037.core1
#print axioms Pack104.FiveSet037.core1
#check Pack104.FiveSet037.tested1
#print axioms Pack104.FiveSet037.tested1
#check Pack104.FiveSet037.core2
#print axioms Pack104.FiveSet037.core2
#check Pack104.FiveSet037.tested2
#print axioms Pack104.FiveSet037.tested2
#check Pack104.FiveSet037.core3
#print axioms Pack104.FiveSet037.core3
#check Pack104.FiveSet037.tested3
#print axioms Pack104.FiveSet037.tested3
#check Pack104.FiveSet037.core4
#print axioms Pack104.FiveSet037.core4
#check Pack104.FiveSet037.tested4
#print axioms Pack104.FiveSet037.tested4
#check Pack104.FiveSet037.proved
#print axioms Pack104.FiveSet037.proved
#check Pack104.FiveSet037.verified
#print axioms Pack104.FiveSet037.verified
#check Pack104.FiveSet038.core0
#print axioms Pack104.FiveSet038.core0
#check Pack104.FiveSet038.tested0
#print axioms Pack104.FiveSet038.tested0
#check Pack104.FiveSet038.core1
#print axioms Pack104.FiveSet038.core1
#check Pack104.FiveSet038.tested1
#print axioms Pack104.FiveSet038.tested1
#check Pack104.FiveSet038.core2
#print axioms Pack104.FiveSet038.core2
#check Pack104.FiveSet038.tested2
#print axioms Pack104.FiveSet038.tested2
#check Pack104.FiveSet038.core3
#print axioms Pack104.FiveSet038.core3
#check Pack104.FiveSet038.tested3
#print axioms Pack104.FiveSet038.tested3
#check Pack104.FiveSet038.core4
#print axioms Pack104.FiveSet038.core4
#check Pack104.FiveSet038.tested4
#print axioms Pack104.FiveSet038.tested4
#check Pack104.FiveSet038.proved
#print axioms Pack104.FiveSet038.proved
#check Pack104.FiveSet038.verified
#print axioms Pack104.FiveSet038.verified
#check Pack104.FiveSet039.core0
#print axioms Pack104.FiveSet039.core0
#check Pack104.FiveSet039.tested0
#print axioms Pack104.FiveSet039.tested0
#check Pack104.FiveSet039.core1
#print axioms Pack104.FiveSet039.core1
#check Pack104.FiveSet039.tested1
#print axioms Pack104.FiveSet039.tested1
#check Pack104.FiveSet039.core2
#print axioms Pack104.FiveSet039.core2
#check Pack104.FiveSet039.tested2
#print axioms Pack104.FiveSet039.tested2
#check Pack104.FiveSet039.core3
#print axioms Pack104.FiveSet039.core3
#check Pack104.FiveSet039.tested3
#print axioms Pack104.FiveSet039.tested3
#check Pack104.FiveSet039.core4
#print axioms Pack104.FiveSet039.core4
#check Pack104.FiveSet039.tested4
#print axioms Pack104.FiveSet039.tested4
#check Pack104.FiveSet039.proved
#print axioms Pack104.FiveSet039.proved
#check Pack104.FiveSet039.verified
#print axioms Pack104.FiveSet039.verified
#check Pack104.FiveSet040.core0
#print axioms Pack104.FiveSet040.core0
#check Pack104.FiveSet040.tested0
#print axioms Pack104.FiveSet040.tested0
#check Pack104.FiveSet040.core1
#print axioms Pack104.FiveSet040.core1
#check Pack104.FiveSet040.tested1
#print axioms Pack104.FiveSet040.tested1
#check Pack104.FiveSet040.core2
#print axioms Pack104.FiveSet040.core2
#check Pack104.FiveSet040.tested2
#print axioms Pack104.FiveSet040.tested2
#check Pack104.FiveSet040.core3
#print axioms Pack104.FiveSet040.core3
#check Pack104.FiveSet040.tested3
#print axioms Pack104.FiveSet040.tested3
#check Pack104.FiveSet040.core4
#print axioms Pack104.FiveSet040.core4
#check Pack104.FiveSet040.tested4
#print axioms Pack104.FiveSet040.tested4
#check Pack104.FiveSet040.proved
#print axioms Pack104.FiveSet040.proved
#check Pack104.FiveSet040.verified
#print axioms Pack104.FiveSet040.verified
#check Pack104.FiveSet041.core0
#print axioms Pack104.FiveSet041.core0
#check Pack104.FiveSet041.tested0
#print axioms Pack104.FiveSet041.tested0
#check Pack104.FiveSet041.core1
#print axioms Pack104.FiveSet041.core1
#check Pack104.FiveSet041.tested1
#print axioms Pack104.FiveSet041.tested1
#check Pack104.FiveSet041.core2
#print axioms Pack104.FiveSet041.core2
#check Pack104.FiveSet041.tested2
#print axioms Pack104.FiveSet041.tested2
#check Pack104.FiveSet041.core3
#print axioms Pack104.FiveSet041.core3
#check Pack104.FiveSet041.tested3
#print axioms Pack104.FiveSet041.tested3
#check Pack104.FiveSet041.core4
#print axioms Pack104.FiveSet041.core4
#check Pack104.FiveSet041.tested4
#print axioms Pack104.FiveSet041.tested4
#check Pack104.FiveSet041.proved
#print axioms Pack104.FiveSet041.proved
#check Pack104.FiveSet041.verified
#print axioms Pack104.FiveSet041.verified
#check Pack104.FiveSet042.core0
#print axioms Pack104.FiveSet042.core0
#check Pack104.FiveSet042.tested0
#print axioms Pack104.FiveSet042.tested0
#check Pack104.FiveSet042.core1
#print axioms Pack104.FiveSet042.core1
#check Pack104.FiveSet042.tested1
#print axioms Pack104.FiveSet042.tested1
#check Pack104.FiveSet042.core2
#print axioms Pack104.FiveSet042.core2
#check Pack104.FiveSet042.tested2
#print axioms Pack104.FiveSet042.tested2
#check Pack104.FiveSet042.core3
#print axioms Pack104.FiveSet042.core3
#check Pack104.FiveSet042.tested3
#print axioms Pack104.FiveSet042.tested3
#check Pack104.FiveSet042.core4
#print axioms Pack104.FiveSet042.core4
#check Pack104.FiveSet042.tested4
#print axioms Pack104.FiveSet042.tested4
#check Pack104.FiveSet042.proved
#print axioms Pack104.FiveSet042.proved
#check Pack104.FiveSet042.verified
#print axioms Pack104.FiveSet042.verified
#check Pack104.FiveSet043.core0
#print axioms Pack104.FiveSet043.core0
#check Pack104.FiveSet043.tested0
#print axioms Pack104.FiveSet043.tested0
#check Pack104.FiveSet043.core1
#print axioms Pack104.FiveSet043.core1
#check Pack104.FiveSet043.tested1
#print axioms Pack104.FiveSet043.tested1
#check Pack104.FiveSet043.core2
#print axioms Pack104.FiveSet043.core2
#check Pack104.FiveSet043.tested2
#print axioms Pack104.FiveSet043.tested2
#check Pack104.FiveSet043.core3
#print axioms Pack104.FiveSet043.core3
#check Pack104.FiveSet043.tested3
#print axioms Pack104.FiveSet043.tested3
#check Pack104.FiveSet043.core4
#print axioms Pack104.FiveSet043.core4
#check Pack104.FiveSet043.tested4
#print axioms Pack104.FiveSet043.tested4
#check Pack104.FiveSet043.proved
#print axioms Pack104.FiveSet043.proved
#check Pack104.FiveSet043.verified
#print axioms Pack104.FiveSet043.verified
#check Close105.PartFive03.verified
#print axioms Close105.PartFive03.verified
#check Pack104.FiveSet044.core0
#print axioms Pack104.FiveSet044.core0
#check Pack104.FiveSet044.tested0
#print axioms Pack104.FiveSet044.tested0
#check Pack104.FiveSet044.core1
#print axioms Pack104.FiveSet044.core1
#check Pack104.FiveSet044.tested1
#print axioms Pack104.FiveSet044.tested1
#check Pack104.FiveSet044.core2
#print axioms Pack104.FiveSet044.core2
#check Pack104.FiveSet044.tested2
#print axioms Pack104.FiveSet044.tested2
#check Pack104.FiveSet044.core3
#print axioms Pack104.FiveSet044.core3
#check Pack104.FiveSet044.tested3
#print axioms Pack104.FiveSet044.tested3
#check Pack104.FiveSet044.core4
#print axioms Pack104.FiveSet044.core4
#check Pack104.FiveSet044.tested4
#print axioms Pack104.FiveSet044.tested4
#check Pack104.FiveSet044.proved
#print axioms Pack104.FiveSet044.proved
#check Pack104.FiveSet044.verified
#print axioms Pack104.FiveSet044.verified
#check Pack104.FiveSet045.core0
#print axioms Pack104.FiveSet045.core0
#check Pack104.FiveSet045.tested0
#print axioms Pack104.FiveSet045.tested0
#check Pack104.FiveSet045.core1
#print axioms Pack104.FiveSet045.core1
#check Pack104.FiveSet045.tested1
#print axioms Pack104.FiveSet045.tested1
#check Pack104.FiveSet045.core2
#print axioms Pack104.FiveSet045.core2
#check Pack104.FiveSet045.tested2
#print axioms Pack104.FiveSet045.tested2
#check Pack104.FiveSet045.core3
#print axioms Pack104.FiveSet045.core3
#check Pack104.FiveSet045.tested3
#print axioms Pack104.FiveSet045.tested3
#check Pack104.FiveSet045.core4
#print axioms Pack104.FiveSet045.core4
#check Pack104.FiveSet045.tested4
#print axioms Pack104.FiveSet045.tested4
#check Pack104.FiveSet045.proved
#print axioms Pack104.FiveSet045.proved
#check Pack104.FiveSet045.verified
#print axioms Pack104.FiveSet045.verified
#check Pack104.FiveSet046.core0
#print axioms Pack104.FiveSet046.core0
#check Pack104.FiveSet046.tested0
#print axioms Pack104.FiveSet046.tested0
#check Pack104.FiveSet046.core1
#print axioms Pack104.FiveSet046.core1
#check Pack104.FiveSet046.tested1
#print axioms Pack104.FiveSet046.tested1
#check Pack104.FiveSet046.core2
#print axioms Pack104.FiveSet046.core2
#check Pack104.FiveSet046.tested2
#print axioms Pack104.FiveSet046.tested2
#check Pack104.FiveSet046.core3
#print axioms Pack104.FiveSet046.core3
#check Pack104.FiveSet046.tested3
#print axioms Pack104.FiveSet046.tested3
#check Pack104.FiveSet046.core4
#print axioms Pack104.FiveSet046.core4
#check Pack104.FiveSet046.tested4
#print axioms Pack104.FiveSet046.tested4
#check Pack104.FiveSet046.proved
#print axioms Pack104.FiveSet046.proved
#check Pack104.FiveSet046.verified
#print axioms Pack104.FiveSet046.verified
#check Pack104.FiveSet047.core0
#print axioms Pack104.FiveSet047.core0
#check Pack104.FiveSet047.tested0
#print axioms Pack104.FiveSet047.tested0
#check Pack104.FiveSet047.core1
#print axioms Pack104.FiveSet047.core1
#check Pack104.FiveSet047.tested1
#print axioms Pack104.FiveSet047.tested1
#check Pack104.FiveSet047.core2
#print axioms Pack104.FiveSet047.core2
#check Pack104.FiveSet047.tested2
#print axioms Pack104.FiveSet047.tested2
#check Pack104.FiveSet047.core3
#print axioms Pack104.FiveSet047.core3
#check Pack104.FiveSet047.tested3
#print axioms Pack104.FiveSet047.tested3
#check Pack104.FiveSet047.core4
#print axioms Pack104.FiveSet047.core4
#check Pack104.FiveSet047.tested4
#print axioms Pack104.FiveSet047.tested4
#check Pack104.FiveSet047.proved
#print axioms Pack104.FiveSet047.proved
#check Pack104.FiveSet047.verified
#print axioms Pack104.FiveSet047.verified
#check Pack104.FiveSet048.core0
#print axioms Pack104.FiveSet048.core0
#check Pack104.FiveSet048.tested0
#print axioms Pack104.FiveSet048.tested0
#check Pack104.FiveSet048.core1
#print axioms Pack104.FiveSet048.core1
#check Pack104.FiveSet048.tested1
#print axioms Pack104.FiveSet048.tested1
#check Pack104.FiveSet048.core2
#print axioms Pack104.FiveSet048.core2
#check Pack104.FiveSet048.tested2
#print axioms Pack104.FiveSet048.tested2
#check Pack104.FiveSet048.core3
#print axioms Pack104.FiveSet048.core3
#check Pack104.FiveSet048.tested3
#print axioms Pack104.FiveSet048.tested3
#check Pack104.FiveSet048.core4
#print axioms Pack104.FiveSet048.core4
#check Pack104.FiveSet048.tested4
#print axioms Pack104.FiveSet048.tested4
#check Pack104.FiveSet048.proved
#print axioms Pack104.FiveSet048.proved
#check Pack104.FiveSet048.verified
#print axioms Pack104.FiveSet048.verified
#check Pack104.FiveSet049.core0
#print axioms Pack104.FiveSet049.core0
#check Pack104.FiveSet049.tested0
#print axioms Pack104.FiveSet049.tested0
#check Pack104.FiveSet049.core1
#print axioms Pack104.FiveSet049.core1
#check Pack104.FiveSet049.tested1
#print axioms Pack104.FiveSet049.tested1
#check Pack104.FiveSet049.core2
#print axioms Pack104.FiveSet049.core2
#check Pack104.FiveSet049.tested2
#print axioms Pack104.FiveSet049.tested2
#check Pack104.FiveSet049.core3
#print axioms Pack104.FiveSet049.core3
#check Pack104.FiveSet049.tested3
#print axioms Pack104.FiveSet049.tested3
#check Pack104.FiveSet049.core4
#print axioms Pack104.FiveSet049.core4
#check Pack104.FiveSet049.tested4
#print axioms Pack104.FiveSet049.tested4
#check Pack104.FiveSet049.proved
#print axioms Pack104.FiveSet049.proved
#check Pack104.FiveSet049.verified
#print axioms Pack104.FiveSet049.verified
#check Pack104.FiveSet050.core0
#print axioms Pack104.FiveSet050.core0
#check Pack104.FiveSet050.tested0
#print axioms Pack104.FiveSet050.tested0
#check Pack104.FiveSet050.core1
#print axioms Pack104.FiveSet050.core1
#check Pack104.FiveSet050.tested1
#print axioms Pack104.FiveSet050.tested1
#check Pack104.FiveSet050.core2
#print axioms Pack104.FiveSet050.core2
#check Pack104.FiveSet050.tested2
#print axioms Pack104.FiveSet050.tested2
#check Pack104.FiveSet050.core3
#print axioms Pack104.FiveSet050.core3
#check Pack104.FiveSet050.tested3
#print axioms Pack104.FiveSet050.tested3
#check Pack104.FiveSet050.core4
#print axioms Pack104.FiveSet050.core4
#check Pack104.FiveSet050.tested4
#print axioms Pack104.FiveSet050.tested4
#check Pack104.FiveSet050.proved
#print axioms Pack104.FiveSet050.proved
#check Pack104.FiveSet050.verified
#print axioms Pack104.FiveSet050.verified
#check Pack104.FiveSet051.core0
#print axioms Pack104.FiveSet051.core0
#check Pack104.FiveSet051.tested0
#print axioms Pack104.FiveSet051.tested0
#check Pack104.FiveSet051.core1
#print axioms Pack104.FiveSet051.core1
#check Pack104.FiveSet051.tested1
#print axioms Pack104.FiveSet051.tested1
#check Pack104.FiveSet051.core2
#print axioms Pack104.FiveSet051.core2
#check Pack104.FiveSet051.tested2
#print axioms Pack104.FiveSet051.tested2
#check Pack104.FiveSet051.core3
#print axioms Pack104.FiveSet051.core3
#check Pack104.FiveSet051.tested3
#print axioms Pack104.FiveSet051.tested3
#check Pack104.FiveSet051.core4
#print axioms Pack104.FiveSet051.core4
#check Pack104.FiveSet051.tested4
#print axioms Pack104.FiveSet051.tested4
#check Pack104.FiveSet051.proved
#print axioms Pack104.FiveSet051.proved
#check Pack104.FiveSet051.verified
#print axioms Pack104.FiveSet051.verified
#check Pack104.FiveSet052.core0
#print axioms Pack104.FiveSet052.core0
#check Pack104.FiveSet052.tested0
#print axioms Pack104.FiveSet052.tested0
#check Pack104.FiveSet052.core1
#print axioms Pack104.FiveSet052.core1
#check Pack104.FiveSet052.tested1
#print axioms Pack104.FiveSet052.tested1
#check Pack104.FiveSet052.core2
#print axioms Pack104.FiveSet052.core2
#check Pack104.FiveSet052.tested2
#print axioms Pack104.FiveSet052.tested2
#check Pack104.FiveSet052.core3
#print axioms Pack104.FiveSet052.core3
#check Pack104.FiveSet052.tested3
#print axioms Pack104.FiveSet052.tested3
#check Pack104.FiveSet052.core4
#print axioms Pack104.FiveSet052.core4
#check Pack104.FiveSet052.tested4
#print axioms Pack104.FiveSet052.tested4
#check Pack104.FiveSet052.proved
#print axioms Pack104.FiveSet052.proved
#check Pack104.FiveSet052.verified
#print axioms Pack104.FiveSet052.verified
#check Pack104.FiveSet053.core0
#print axioms Pack104.FiveSet053.core0
#check Pack104.FiveSet053.tested0
#print axioms Pack104.FiveSet053.tested0
#check Pack104.FiveSet053.core1
#print axioms Pack104.FiveSet053.core1
#check Pack104.FiveSet053.tested1
#print axioms Pack104.FiveSet053.tested1
#check Pack104.FiveSet053.core2
#print axioms Pack104.FiveSet053.core2
#check Pack104.FiveSet053.tested2
#print axioms Pack104.FiveSet053.tested2
#check Pack104.FiveSet053.core3
#print axioms Pack104.FiveSet053.core3
#check Pack104.FiveSet053.tested3
#print axioms Pack104.FiveSet053.tested3
#check Pack104.FiveSet053.core4
#print axioms Pack104.FiveSet053.core4
#check Pack104.FiveSet053.tested4
#print axioms Pack104.FiveSet053.tested4
#check Pack104.FiveSet053.proved
#print axioms Pack104.FiveSet053.proved
#check Pack104.FiveSet053.verified
#print axioms Pack104.FiveSet053.verified
#check Pack104.FiveSet054.core0
#print axioms Pack104.FiveSet054.core0
#check Pack104.FiveSet054.tested0
#print axioms Pack104.FiveSet054.tested0
#check Pack104.FiveSet054.core1
#print axioms Pack104.FiveSet054.core1
#check Pack104.FiveSet054.tested1
#print axioms Pack104.FiveSet054.tested1
#check Pack104.FiveSet054.core2
#print axioms Pack104.FiveSet054.core2
#check Pack104.FiveSet054.tested2
#print axioms Pack104.FiveSet054.tested2
#check Pack104.FiveSet054.core3
#print axioms Pack104.FiveSet054.core3
#check Pack104.FiveSet054.tested3
#print axioms Pack104.FiveSet054.tested3
#check Pack104.FiveSet054.core4
#print axioms Pack104.FiveSet054.core4
#check Pack104.FiveSet054.tested4
#print axioms Pack104.FiveSet054.tested4
#check Pack104.FiveSet054.proved
#print axioms Pack104.FiveSet054.proved
#check Pack104.FiveSet054.verified
#print axioms Pack104.FiveSet054.verified
#check Close105.PartFive04.verified
#print axioms Close105.PartFive04.verified
#check Pack104.FiveSet055.core0
#print axioms Pack104.FiveSet055.core0
#check Pack104.FiveSet055.tested0
#print axioms Pack104.FiveSet055.tested0
#check Pack104.FiveSet055.core1
#print axioms Pack104.FiveSet055.core1
#check Pack104.FiveSet055.tested1
#print axioms Pack104.FiveSet055.tested1
#check Pack104.FiveSet055.core2
#print axioms Pack104.FiveSet055.core2
#check Pack104.FiveSet055.tested2
#print axioms Pack104.FiveSet055.tested2
#check Pack104.FiveSet055.core3
#print axioms Pack104.FiveSet055.core3
#check Pack104.FiveSet055.tested3
#print axioms Pack104.FiveSet055.tested3
#check Pack104.FiveSet055.core4
#print axioms Pack104.FiveSet055.core4
#check Pack104.FiveSet055.tested4
#print axioms Pack104.FiveSet055.tested4
#check Pack104.FiveSet055.proved
#print axioms Pack104.FiveSet055.proved
#check Pack104.FiveSet055.verified
#print axioms Pack104.FiveSet055.verified
#check Pack104.FiveSet056.core0
#print axioms Pack104.FiveSet056.core0
#check Pack104.FiveSet056.tested0
#print axioms Pack104.FiveSet056.tested0
#check Pack104.FiveSet056.core1
#print axioms Pack104.FiveSet056.core1
#check Pack104.FiveSet056.tested1
#print axioms Pack104.FiveSet056.tested1
#check Pack104.FiveSet056.core2
#print axioms Pack104.FiveSet056.core2
#check Pack104.FiveSet056.tested2
#print axioms Pack104.FiveSet056.tested2
#check Pack104.FiveSet056.core3
#print axioms Pack104.FiveSet056.core3
#check Pack104.FiveSet056.tested3
#print axioms Pack104.FiveSet056.tested3
#check Pack104.FiveSet056.core4
#print axioms Pack104.FiveSet056.core4
#check Pack104.FiveSet056.tested4
#print axioms Pack104.FiveSet056.tested4
#check Pack104.FiveSet056.proved
#print axioms Pack104.FiveSet056.proved
#check Pack104.FiveSet056.verified
#print axioms Pack104.FiveSet056.verified
#check Pack104.FiveSet057.core0
#print axioms Pack104.FiveSet057.core0
#check Pack104.FiveSet057.tested0
#print axioms Pack104.FiveSet057.tested0
#check Pack104.FiveSet057.core1
#print axioms Pack104.FiveSet057.core1
#check Pack104.FiveSet057.tested1
#print axioms Pack104.FiveSet057.tested1
#check Pack104.FiveSet057.core2
#print axioms Pack104.FiveSet057.core2
#check Pack104.FiveSet057.tested2
#print axioms Pack104.FiveSet057.tested2
#check Pack104.FiveSet057.core3
#print axioms Pack104.FiveSet057.core3
#check Pack104.FiveSet057.tested3
#print axioms Pack104.FiveSet057.tested3
#check Pack104.FiveSet057.core4
#print axioms Pack104.FiveSet057.core4
#check Pack104.FiveSet057.tested4
#print axioms Pack104.FiveSet057.tested4
#check Pack104.FiveSet057.proved
#print axioms Pack104.FiveSet057.proved
#check Pack104.FiveSet057.verified
#print axioms Pack104.FiveSet057.verified
#check Pack104.FiveSet058.core0
#print axioms Pack104.FiveSet058.core0
#check Pack104.FiveSet058.tested0
#print axioms Pack104.FiveSet058.tested0
#check Pack104.FiveSet058.core1
#print axioms Pack104.FiveSet058.core1
#check Pack104.FiveSet058.tested1
#print axioms Pack104.FiveSet058.tested1
#check Pack104.FiveSet058.core2
#print axioms Pack104.FiveSet058.core2
#check Pack104.FiveSet058.tested2
#print axioms Pack104.FiveSet058.tested2
#check Pack104.FiveSet058.core3
#print axioms Pack104.FiveSet058.core3
#check Pack104.FiveSet058.tested3
#print axioms Pack104.FiveSet058.tested3
#check Pack104.FiveSet058.core4
#print axioms Pack104.FiveSet058.core4
#check Pack104.FiveSet058.tested4
#print axioms Pack104.FiveSet058.tested4
#check Pack104.FiveSet058.proved
#print axioms Pack104.FiveSet058.proved
#check Pack104.FiveSet058.verified
#print axioms Pack104.FiveSet058.verified
#check Pack104.FiveSet059.core0
#print axioms Pack104.FiveSet059.core0
#check Pack104.FiveSet059.tested0
#print axioms Pack104.FiveSet059.tested0
#check Pack104.FiveSet059.core1
#print axioms Pack104.FiveSet059.core1
#check Pack104.FiveSet059.tested1
#print axioms Pack104.FiveSet059.tested1
#check Pack104.FiveSet059.core2
#print axioms Pack104.FiveSet059.core2
#check Pack104.FiveSet059.tested2
#print axioms Pack104.FiveSet059.tested2
#check Pack104.FiveSet059.core3
#print axioms Pack104.FiveSet059.core3
#check Pack104.FiveSet059.tested3
#print axioms Pack104.FiveSet059.tested3
#check Pack104.FiveSet059.core4
#print axioms Pack104.FiveSet059.core4
#check Pack104.FiveSet059.tested4
#print axioms Pack104.FiveSet059.tested4
#check Pack104.FiveSet059.proved
#print axioms Pack104.FiveSet059.proved
#check Pack104.FiveSet059.verified
#print axioms Pack104.FiveSet059.verified
#check Pack104.FiveSet060.core0
#print axioms Pack104.FiveSet060.core0
#check Pack104.FiveSet060.tested0
#print axioms Pack104.FiveSet060.tested0
#check Pack104.FiveSet060.core1
#print axioms Pack104.FiveSet060.core1
#check Pack104.FiveSet060.tested1
#print axioms Pack104.FiveSet060.tested1
#check Pack104.FiveSet060.core2
#print axioms Pack104.FiveSet060.core2
#check Pack104.FiveSet060.tested2
#print axioms Pack104.FiveSet060.tested2
#check Pack104.FiveSet060.core3
#print axioms Pack104.FiveSet060.core3
#check Pack104.FiveSet060.tested3
#print axioms Pack104.FiveSet060.tested3
#check Pack104.FiveSet060.core4
#print axioms Pack104.FiveSet060.core4
#check Pack104.FiveSet060.tested4
#print axioms Pack104.FiveSet060.tested4
#check Pack104.FiveSet060.proved
#print axioms Pack104.FiveSet060.proved
#check Pack104.FiveSet060.verified
#print axioms Pack104.FiveSet060.verified
#check Pack104.FiveSet061.core0
#print axioms Pack104.FiveSet061.core0
#check Pack104.FiveSet061.tested0
#print axioms Pack104.FiveSet061.tested0
#check Pack104.FiveSet061.core1
#print axioms Pack104.FiveSet061.core1
#check Pack104.FiveSet061.tested1
#print axioms Pack104.FiveSet061.tested1
#check Pack104.FiveSet061.core2
#print axioms Pack104.FiveSet061.core2
#check Pack104.FiveSet061.tested2
#print axioms Pack104.FiveSet061.tested2
#check Pack104.FiveSet061.core3
#print axioms Pack104.FiveSet061.core3
#check Pack104.FiveSet061.tested3
#print axioms Pack104.FiveSet061.tested3
#check Pack104.FiveSet061.core4
#print axioms Pack104.FiveSet061.core4
#check Pack104.FiveSet061.tested4
#print axioms Pack104.FiveSet061.tested4
#check Pack104.FiveSet061.proved
#print axioms Pack104.FiveSet061.proved
#check Pack104.FiveSet061.verified
#print axioms Pack104.FiveSet061.verified
#check Pack104.FiveSet062.core0
#print axioms Pack104.FiveSet062.core0
#check Pack104.FiveSet062.tested0
#print axioms Pack104.FiveSet062.tested0
#check Pack104.FiveSet062.core1
#print axioms Pack104.FiveSet062.core1
#check Pack104.FiveSet062.tested1
#print axioms Pack104.FiveSet062.tested1
#check Pack104.FiveSet062.core2
#print axioms Pack104.FiveSet062.core2
#check Pack104.FiveSet062.tested2
#print axioms Pack104.FiveSet062.tested2
#check Pack104.FiveSet062.core3
#print axioms Pack104.FiveSet062.core3
#check Pack104.FiveSet062.tested3
#print axioms Pack104.FiveSet062.tested3
#check Pack104.FiveSet062.core4
#print axioms Pack104.FiveSet062.core4
#check Pack104.FiveSet062.tested4
#print axioms Pack104.FiveSet062.tested4
#check Pack104.FiveSet062.proved
#print axioms Pack104.FiveSet062.proved
#check Pack104.FiveSet062.verified
#print axioms Pack104.FiveSet062.verified
#check Pack104.FiveSet063.core0
#print axioms Pack104.FiveSet063.core0
#check Pack104.FiveSet063.tested0
#print axioms Pack104.FiveSet063.tested0
#check Pack104.FiveSet063.core1
#print axioms Pack104.FiveSet063.core1
#check Pack104.FiveSet063.tested1
#print axioms Pack104.FiveSet063.tested1
#check Pack104.FiveSet063.core2
#print axioms Pack104.FiveSet063.core2
#check Pack104.FiveSet063.tested2
#print axioms Pack104.FiveSet063.tested2
#check Pack104.FiveSet063.core3
#print axioms Pack104.FiveSet063.core3
#check Pack104.FiveSet063.tested3
#print axioms Pack104.FiveSet063.tested3
#check Pack104.FiveSet063.core4
#print axioms Pack104.FiveSet063.core4
#check Pack104.FiveSet063.tested4
#print axioms Pack104.FiveSet063.tested4
#check Pack104.FiveSet063.proved
#print axioms Pack104.FiveSet063.proved
#check Pack104.FiveSet063.verified
#print axioms Pack104.FiveSet063.verified
#check Pack104.FiveSet064.core0
#print axioms Pack104.FiveSet064.core0
#check Pack104.FiveSet064.tested0
#print axioms Pack104.FiveSet064.tested0
#check Pack104.FiveSet064.core1
#print axioms Pack104.FiveSet064.core1
#check Pack104.FiveSet064.tested1
#print axioms Pack104.FiveSet064.tested1
#check Pack104.FiveSet064.core2
#print axioms Pack104.FiveSet064.core2
#check Pack104.FiveSet064.tested2
#print axioms Pack104.FiveSet064.tested2
#check Pack104.FiveSet064.core3
#print axioms Pack104.FiveSet064.core3
#check Pack104.FiveSet064.tested3
#print axioms Pack104.FiveSet064.tested3
#check Pack104.FiveSet064.core4
#print axioms Pack104.FiveSet064.core4
#check Pack104.FiveSet064.tested4
#print axioms Pack104.FiveSet064.tested4
#check Pack104.FiveSet064.proved
#print axioms Pack104.FiveSet064.proved
#check Pack104.FiveSet064.verified
#print axioms Pack104.FiveSet064.verified
#check Pack104.FiveSet065.core0
#print axioms Pack104.FiveSet065.core0
#check Pack104.FiveSet065.tested0
#print axioms Pack104.FiveSet065.tested0
#check Pack104.FiveSet065.core1
#print axioms Pack104.FiveSet065.core1
#check Pack104.FiveSet065.tested1
#print axioms Pack104.FiveSet065.tested1
#check Pack104.FiveSet065.core2
#print axioms Pack104.FiveSet065.core2
#check Pack104.FiveSet065.tested2
#print axioms Pack104.FiveSet065.tested2
#check Pack104.FiveSet065.core3
#print axioms Pack104.FiveSet065.core3
#check Pack104.FiveSet065.tested3
#print axioms Pack104.FiveSet065.tested3
#check Pack104.FiveSet065.core4
#print axioms Pack104.FiveSet065.core4
#check Pack104.FiveSet065.tested4
#print axioms Pack104.FiveSet065.tested4
#check Pack104.FiveSet065.proved
#print axioms Pack104.FiveSet065.proved
#check Pack104.FiveSet065.verified
#print axioms Pack104.FiveSet065.verified
#check Close105.PartFive05.verified
#print axioms Close105.PartFive05.verified
#check Pack104.FiveSet066.core0
#print axioms Pack104.FiveSet066.core0
#check Pack104.FiveSet066.tested0
#print axioms Pack104.FiveSet066.tested0
#check Pack104.FiveSet066.core1
#print axioms Pack104.FiveSet066.core1
#check Pack104.FiveSet066.tested1
#print axioms Pack104.FiveSet066.tested1
#check Pack104.FiveSet066.core2
#print axioms Pack104.FiveSet066.core2
#check Pack104.FiveSet066.tested2
#print axioms Pack104.FiveSet066.tested2
#check Pack104.FiveSet066.core3
#print axioms Pack104.FiveSet066.core3
#check Pack104.FiveSet066.tested3
#print axioms Pack104.FiveSet066.tested3
#check Pack104.FiveSet066.core4
#print axioms Pack104.FiveSet066.core4
#check Pack104.FiveSet066.tested4
#print axioms Pack104.FiveSet066.tested4
#check Pack104.FiveSet066.proved
#print axioms Pack104.FiveSet066.proved
#check Pack104.FiveSet066.verified
#print axioms Pack104.FiveSet066.verified
#check Pack104.FiveSet067.core0
#print axioms Pack104.FiveSet067.core0
#check Pack104.FiveSet067.tested0
#print axioms Pack104.FiveSet067.tested0
#check Pack104.FiveSet067.core1
#print axioms Pack104.FiveSet067.core1
#check Pack104.FiveSet067.tested1
#print axioms Pack104.FiveSet067.tested1
#check Pack104.FiveSet067.core2
#print axioms Pack104.FiveSet067.core2
#check Pack104.FiveSet067.tested2
#print axioms Pack104.FiveSet067.tested2
#check Pack104.FiveSet067.core3
#print axioms Pack104.FiveSet067.core3
#check Pack104.FiveSet067.tested3
#print axioms Pack104.FiveSet067.tested3
#check Pack104.FiveSet067.core4
#print axioms Pack104.FiveSet067.core4
#check Pack104.FiveSet067.tested4
#print axioms Pack104.FiveSet067.tested4
#check Pack104.FiveSet067.proved
#print axioms Pack104.FiveSet067.proved
#check Pack104.FiveSet067.verified
#print axioms Pack104.FiveSet067.verified
#check Pack104.FiveSet068.core0
#print axioms Pack104.FiveSet068.core0
#check Pack104.FiveSet068.tested0
#print axioms Pack104.FiveSet068.tested0
#check Pack104.FiveSet068.core1
#print axioms Pack104.FiveSet068.core1
#check Pack104.FiveSet068.tested1
#print axioms Pack104.FiveSet068.tested1
#check Pack104.FiveSet068.core2
#print axioms Pack104.FiveSet068.core2
#check Pack104.FiveSet068.tested2
#print axioms Pack104.FiveSet068.tested2
#check Pack104.FiveSet068.core3
#print axioms Pack104.FiveSet068.core3
#check Pack104.FiveSet068.tested3
#print axioms Pack104.FiveSet068.tested3
#check Pack104.FiveSet068.core4
#print axioms Pack104.FiveSet068.core4
#check Pack104.FiveSet068.tested4
#print axioms Pack104.FiveSet068.tested4
#check Pack104.FiveSet068.proved
#print axioms Pack104.FiveSet068.proved
#check Pack104.FiveSet068.verified
#print axioms Pack104.FiveSet068.verified
#check Pack104.FiveSet069.core0
#print axioms Pack104.FiveSet069.core0
#check Pack104.FiveSet069.tested0
#print axioms Pack104.FiveSet069.tested0
#check Pack104.FiveSet069.core1
#print axioms Pack104.FiveSet069.core1
#check Pack104.FiveSet069.tested1
#print axioms Pack104.FiveSet069.tested1
#check Pack104.FiveSet069.core2
#print axioms Pack104.FiveSet069.core2
#check Pack104.FiveSet069.tested2
#print axioms Pack104.FiveSet069.tested2
#check Pack104.FiveSet069.core3
#print axioms Pack104.FiveSet069.core3
#check Pack104.FiveSet069.tested3
#print axioms Pack104.FiveSet069.tested3
#check Pack104.FiveSet069.core4
#print axioms Pack104.FiveSet069.core4
#check Pack104.FiveSet069.tested4
#print axioms Pack104.FiveSet069.tested4
#check Pack104.FiveSet069.proved
#print axioms Pack104.FiveSet069.proved
#check Pack104.FiveSet069.verified
#print axioms Pack104.FiveSet069.verified
#check Pack104.FiveSet070.core0
#print axioms Pack104.FiveSet070.core0
#check Pack104.FiveSet070.tested0
#print axioms Pack104.FiveSet070.tested0
#check Pack104.FiveSet070.core1
#print axioms Pack104.FiveSet070.core1
#check Pack104.FiveSet070.tested1
#print axioms Pack104.FiveSet070.tested1
#check Pack104.FiveSet070.core2
#print axioms Pack104.FiveSet070.core2
#check Pack104.FiveSet070.tested2
#print axioms Pack104.FiveSet070.tested2
#check Pack104.FiveSet070.core3
#print axioms Pack104.FiveSet070.core3
#check Pack104.FiveSet070.tested3
#print axioms Pack104.FiveSet070.tested3
#check Pack104.FiveSet070.core4
#print axioms Pack104.FiveSet070.core4
#check Pack104.FiveSet070.tested4
#print axioms Pack104.FiveSet070.tested4
#check Pack104.FiveSet070.proved
#print axioms Pack104.FiveSet070.proved
#check Pack104.FiveSet070.verified
#print axioms Pack104.FiveSet070.verified
#check Pack104.FiveSet071.core0
#print axioms Pack104.FiveSet071.core0
#check Pack104.FiveSet071.tested0
#print axioms Pack104.FiveSet071.tested0
#check Pack104.FiveSet071.core1
#print axioms Pack104.FiveSet071.core1
#check Pack104.FiveSet071.tested1
#print axioms Pack104.FiveSet071.tested1
#check Pack104.FiveSet071.core2
#print axioms Pack104.FiveSet071.core2
#check Pack104.FiveSet071.tested2
#print axioms Pack104.FiveSet071.tested2
#check Pack104.FiveSet071.core3
#print axioms Pack104.FiveSet071.core3
#check Pack104.FiveSet071.tested3
#print axioms Pack104.FiveSet071.tested3
#check Pack104.FiveSet071.core4
#print axioms Pack104.FiveSet071.core4
#check Pack104.FiveSet071.tested4
#print axioms Pack104.FiveSet071.tested4
#check Pack104.FiveSet071.proved
#print axioms Pack104.FiveSet071.proved
#check Pack104.FiveSet071.verified
#print axioms Pack104.FiveSet071.verified
#check Pack104.FiveSet072.core0
#print axioms Pack104.FiveSet072.core0
#check Pack104.FiveSet072.tested0
#print axioms Pack104.FiveSet072.tested0
#check Pack104.FiveSet072.core1
#print axioms Pack104.FiveSet072.core1
#check Pack104.FiveSet072.tested1
#print axioms Pack104.FiveSet072.tested1
#check Pack104.FiveSet072.core2
#print axioms Pack104.FiveSet072.core2
#check Pack104.FiveSet072.tested2
#print axioms Pack104.FiveSet072.tested2
#check Pack104.FiveSet072.core3
#print axioms Pack104.FiveSet072.core3
#check Pack104.FiveSet072.tested3
#print axioms Pack104.FiveSet072.tested3
#check Pack104.FiveSet072.core4
#print axioms Pack104.FiveSet072.core4
#check Pack104.FiveSet072.tested4
#print axioms Pack104.FiveSet072.tested4
#check Pack104.FiveSet072.proved
#print axioms Pack104.FiveSet072.proved
#check Pack104.FiveSet072.verified
#print axioms Pack104.FiveSet072.verified
#check Pack104.FiveSet073.core0
#print axioms Pack104.FiveSet073.core0
#check Pack104.FiveSet073.tested0
#print axioms Pack104.FiveSet073.tested0
#check Pack104.FiveSet073.core1
#print axioms Pack104.FiveSet073.core1
#check Pack104.FiveSet073.tested1
#print axioms Pack104.FiveSet073.tested1
#check Pack104.FiveSet073.core2
#print axioms Pack104.FiveSet073.core2
#check Pack104.FiveSet073.tested2
#print axioms Pack104.FiveSet073.tested2
#check Pack104.FiveSet073.core3
#print axioms Pack104.FiveSet073.core3
#check Pack104.FiveSet073.tested3
#print axioms Pack104.FiveSet073.tested3
#check Pack104.FiveSet073.core4
#print axioms Pack104.FiveSet073.core4
#check Pack104.FiveSet073.tested4
#print axioms Pack104.FiveSet073.tested4
#check Pack104.FiveSet073.proved
#print axioms Pack104.FiveSet073.proved
#check Pack104.FiveSet073.verified
#print axioms Pack104.FiveSet073.verified
#check Pack104.FiveSet074.core0
#print axioms Pack104.FiveSet074.core0
#check Pack104.FiveSet074.tested0
#print axioms Pack104.FiveSet074.tested0
#check Pack104.FiveSet074.core1
#print axioms Pack104.FiveSet074.core1
#check Pack104.FiveSet074.tested1
#print axioms Pack104.FiveSet074.tested1
#check Pack104.FiveSet074.core2
#print axioms Pack104.FiveSet074.core2
#check Pack104.FiveSet074.tested2
#print axioms Pack104.FiveSet074.tested2
#check Pack104.FiveSet074.core3
#print axioms Pack104.FiveSet074.core3
#check Pack104.FiveSet074.tested3
#print axioms Pack104.FiveSet074.tested3
#check Pack104.FiveSet074.core4
#print axioms Pack104.FiveSet074.core4
#check Pack104.FiveSet074.tested4
#print axioms Pack104.FiveSet074.tested4
#check Pack104.FiveSet074.proved
#print axioms Pack104.FiveSet074.proved
#check Pack104.FiveSet074.verified
#print axioms Pack104.FiveSet074.verified
#check Pack104.FiveSet075.core0
#print axioms Pack104.FiveSet075.core0
#check Pack104.FiveSet075.tested0
#print axioms Pack104.FiveSet075.tested0
#check Pack104.FiveSet075.core1
#print axioms Pack104.FiveSet075.core1
#check Pack104.FiveSet075.tested1
#print axioms Pack104.FiveSet075.tested1
#check Pack104.FiveSet075.core2
#print axioms Pack104.FiveSet075.core2
#check Pack104.FiveSet075.tested2
#print axioms Pack104.FiveSet075.tested2
#check Pack104.FiveSet075.core3
#print axioms Pack104.FiveSet075.core3
#check Pack104.FiveSet075.tested3
#print axioms Pack104.FiveSet075.tested3
#check Pack104.FiveSet075.core4
#print axioms Pack104.FiveSet075.core4
#check Pack104.FiveSet075.tested4
#print axioms Pack104.FiveSet075.tested4
#check Pack104.FiveSet075.proved
#print axioms Pack104.FiveSet075.proved
#check Pack104.FiveSet075.verified
#print axioms Pack104.FiveSet075.verified
#check Pack104.FiveSet076.core0
#print axioms Pack104.FiveSet076.core0
#check Pack104.FiveSet076.tested0
#print axioms Pack104.FiveSet076.tested0
#check Pack104.FiveSet076.core1
#print axioms Pack104.FiveSet076.core1
#check Pack104.FiveSet076.tested1
#print axioms Pack104.FiveSet076.tested1
#check Pack104.FiveSet076.core2
#print axioms Pack104.FiveSet076.core2
#check Pack104.FiveSet076.tested2
#print axioms Pack104.FiveSet076.tested2
#check Pack104.FiveSet076.core3
#print axioms Pack104.FiveSet076.core3
#check Pack104.FiveSet076.tested3
#print axioms Pack104.FiveSet076.tested3
#check Pack104.FiveSet076.core4
#print axioms Pack104.FiveSet076.core4
#check Pack104.FiveSet076.tested4
#print axioms Pack104.FiveSet076.tested4
#check Pack104.FiveSet076.proved
#print axioms Pack104.FiveSet076.proved
#check Pack104.FiveSet076.verified
#print axioms Pack104.FiveSet076.verified
#check Close105.PartFive06.verified
#print axioms Close105.PartFive06.verified
#check Pack104.FiveSet077.core0
#print axioms Pack104.FiveSet077.core0
#check Pack104.FiveSet077.tested0
#print axioms Pack104.FiveSet077.tested0
#check Pack104.FiveSet077.core1
#print axioms Pack104.FiveSet077.core1
#check Pack104.FiveSet077.tested1
#print axioms Pack104.FiveSet077.tested1
#check Pack104.FiveSet077.core2
#print axioms Pack104.FiveSet077.core2
#check Pack104.FiveSet077.tested2
#print axioms Pack104.FiveSet077.tested2
#check Pack104.FiveSet077.core3
#print axioms Pack104.FiveSet077.core3
#check Pack104.FiveSet077.tested3
#print axioms Pack104.FiveSet077.tested3
#check Pack104.FiveSet077.core4
#print axioms Pack104.FiveSet077.core4
#check Pack104.FiveSet077.tested4
#print axioms Pack104.FiveSet077.tested4
#check Pack104.FiveSet077.proved
#print axioms Pack104.FiveSet077.proved
#check Pack104.FiveSet077.verified
#print axioms Pack104.FiveSet077.verified
#check Pack104.FiveSet078.core0
#print axioms Pack104.FiveSet078.core0
#check Pack104.FiveSet078.tested0
#print axioms Pack104.FiveSet078.tested0
#check Pack104.FiveSet078.core1
#print axioms Pack104.FiveSet078.core1
#check Pack104.FiveSet078.tested1
#print axioms Pack104.FiveSet078.tested1
#check Pack104.FiveSet078.core2
#print axioms Pack104.FiveSet078.core2
#check Pack104.FiveSet078.tested2
#print axioms Pack104.FiveSet078.tested2
#check Pack104.FiveSet078.core3
#print axioms Pack104.FiveSet078.core3
#check Pack104.FiveSet078.tested3
#print axioms Pack104.FiveSet078.tested3
#check Pack104.FiveSet078.core4
#print axioms Pack104.FiveSet078.core4
#check Pack104.FiveSet078.tested4
#print axioms Pack104.FiveSet078.tested4
#check Pack104.FiveSet078.proved
#print axioms Pack104.FiveSet078.proved
#check Pack104.FiveSet078.verified
#print axioms Pack104.FiveSet078.verified
#check Pack104.FiveSet079.core0
#print axioms Pack104.FiveSet079.core0
#check Pack104.FiveSet079.tested0
#print axioms Pack104.FiveSet079.tested0
#check Pack104.FiveSet079.core1
#print axioms Pack104.FiveSet079.core1
#check Pack104.FiveSet079.tested1
#print axioms Pack104.FiveSet079.tested1
#check Pack104.FiveSet079.core2
#print axioms Pack104.FiveSet079.core2
#check Pack104.FiveSet079.tested2
#print axioms Pack104.FiveSet079.tested2
#check Pack104.FiveSet079.core3
#print axioms Pack104.FiveSet079.core3
#check Pack104.FiveSet079.tested3
#print axioms Pack104.FiveSet079.tested3
#check Pack104.FiveSet079.core4
#print axioms Pack104.FiveSet079.core4
#check Pack104.FiveSet079.tested4
#print axioms Pack104.FiveSet079.tested4
#check Pack104.FiveSet079.proved
#print axioms Pack104.FiveSet079.proved
#check Pack104.FiveSet079.verified
#print axioms Pack104.FiveSet079.verified
#check Pack104.FiveSet080.core0
#print axioms Pack104.FiveSet080.core0
#check Pack104.FiveSet080.tested0
#print axioms Pack104.FiveSet080.tested0
#check Pack104.FiveSet080.core1
#print axioms Pack104.FiveSet080.core1
#check Pack104.FiveSet080.tested1
#print axioms Pack104.FiveSet080.tested1
#check Pack104.FiveSet080.core2
#print axioms Pack104.FiveSet080.core2
#check Pack104.FiveSet080.tested2
#print axioms Pack104.FiveSet080.tested2
#check Pack104.FiveSet080.core3
#print axioms Pack104.FiveSet080.core3
#check Pack104.FiveSet080.tested3
#print axioms Pack104.FiveSet080.tested3
#check Pack104.FiveSet080.core4
#print axioms Pack104.FiveSet080.core4
#check Pack104.FiveSet080.tested4
#print axioms Pack104.FiveSet080.tested4
#check Pack104.FiveSet080.proved
#print axioms Pack104.FiveSet080.proved
#check Pack104.FiveSet080.verified
#print axioms Pack104.FiveSet080.verified
#check Pack104.FiveSet081.core0
#print axioms Pack104.FiveSet081.core0
#check Pack104.FiveSet081.tested0
#print axioms Pack104.FiveSet081.tested0
#check Pack104.FiveSet081.core1
#print axioms Pack104.FiveSet081.core1
#check Pack104.FiveSet081.tested1
#print axioms Pack104.FiveSet081.tested1
#check Pack104.FiveSet081.core2
#print axioms Pack104.FiveSet081.core2
#check Pack104.FiveSet081.tested2
#print axioms Pack104.FiveSet081.tested2
#check Pack104.FiveSet081.core3
#print axioms Pack104.FiveSet081.core3
#check Pack104.FiveSet081.tested3
#print axioms Pack104.FiveSet081.tested3
#check Pack104.FiveSet081.core4
#print axioms Pack104.FiveSet081.core4
#check Pack104.FiveSet081.tested4
#print axioms Pack104.FiveSet081.tested4
#check Pack104.FiveSet081.proved
#print axioms Pack104.FiveSet081.proved
#check Pack104.FiveSet081.verified
#print axioms Pack104.FiveSet081.verified
#check Pack104.FiveSet082.core0
#print axioms Pack104.FiveSet082.core0
#check Pack104.FiveSet082.tested0
#print axioms Pack104.FiveSet082.tested0
#check Pack104.FiveSet082.core1
#print axioms Pack104.FiveSet082.core1
#check Pack104.FiveSet082.tested1
#print axioms Pack104.FiveSet082.tested1
#check Pack104.FiveSet082.core2
#print axioms Pack104.FiveSet082.core2
#check Pack104.FiveSet082.tested2
#print axioms Pack104.FiveSet082.tested2
#check Pack104.FiveSet082.core3
#print axioms Pack104.FiveSet082.core3
#check Pack104.FiveSet082.tested3
#print axioms Pack104.FiveSet082.tested3
#check Pack104.FiveSet082.core4
#print axioms Pack104.FiveSet082.core4
#check Pack104.FiveSet082.tested4
#print axioms Pack104.FiveSet082.tested4
#check Pack104.FiveSet082.proved
#print axioms Pack104.FiveSet082.proved
#check Pack104.FiveSet082.verified
#print axioms Pack104.FiveSet082.verified
#check Pack104.FiveSet083.core0
#print axioms Pack104.FiveSet083.core0
#check Pack104.FiveSet083.tested0
#print axioms Pack104.FiveSet083.tested0
#check Pack104.FiveSet083.core1
#print axioms Pack104.FiveSet083.core1
#check Pack104.FiveSet083.tested1
#print axioms Pack104.FiveSet083.tested1
#check Pack104.FiveSet083.core2
#print axioms Pack104.FiveSet083.core2
#check Pack104.FiveSet083.tested2
#print axioms Pack104.FiveSet083.tested2
#check Pack104.FiveSet083.core3
#print axioms Pack104.FiveSet083.core3
#check Pack104.FiveSet083.tested3
#print axioms Pack104.FiveSet083.tested3
#check Pack104.FiveSet083.core4
#print axioms Pack104.FiveSet083.core4
#check Pack104.FiveSet083.tested4
#print axioms Pack104.FiveSet083.tested4
#check Pack104.FiveSet083.proved
#print axioms Pack104.FiveSet083.proved
#check Pack104.FiveSet083.verified
#print axioms Pack104.FiveSet083.verified
#check Pack104.FiveSet084.core0
#print axioms Pack104.FiveSet084.core0
#check Pack104.FiveSet084.tested0
#print axioms Pack104.FiveSet084.tested0
#check Pack104.FiveSet084.core1
#print axioms Pack104.FiveSet084.core1
#check Pack104.FiveSet084.tested1
#print axioms Pack104.FiveSet084.tested1
#check Pack104.FiveSet084.core2
#print axioms Pack104.FiveSet084.core2
#check Pack104.FiveSet084.tested2
#print axioms Pack104.FiveSet084.tested2
#check Pack104.FiveSet084.core3
#print axioms Pack104.FiveSet084.core3
#check Pack104.FiveSet084.tested3
#print axioms Pack104.FiveSet084.tested3
#check Pack104.FiveSet084.core4
#print axioms Pack104.FiveSet084.core4
#check Pack104.FiveSet084.tested4
#print axioms Pack104.FiveSet084.tested4
#check Pack104.FiveSet084.proved
#print axioms Pack104.FiveSet084.proved
#check Pack104.FiveSet084.verified
#print axioms Pack104.FiveSet084.verified
#check Pack104.FiveSet085.core0
#print axioms Pack104.FiveSet085.core0
#check Pack104.FiveSet085.tested0
#print axioms Pack104.FiveSet085.tested0
#check Pack104.FiveSet085.core1
#print axioms Pack104.FiveSet085.core1
#check Pack104.FiveSet085.tested1
#print axioms Pack104.FiveSet085.tested1
#check Pack104.FiveSet085.core2
#print axioms Pack104.FiveSet085.core2
#check Pack104.FiveSet085.tested2
#print axioms Pack104.FiveSet085.tested2
#check Pack104.FiveSet085.core3
#print axioms Pack104.FiveSet085.core3
#check Pack104.FiveSet085.tested3
#print axioms Pack104.FiveSet085.tested3
#check Pack104.FiveSet085.core4
#print axioms Pack104.FiveSet085.core4
#check Pack104.FiveSet085.tested4
#print axioms Pack104.FiveSet085.tested4
#check Pack104.FiveSet085.proved
#print axioms Pack104.FiveSet085.proved
#check Pack104.FiveSet085.verified
#print axioms Pack104.FiveSet085.verified
#check Pack104.FiveSet086.core0
#print axioms Pack104.FiveSet086.core0
#check Pack104.FiveSet086.tested0
#print axioms Pack104.FiveSet086.tested0
#check Pack104.FiveSet086.core1
#print axioms Pack104.FiveSet086.core1
#check Pack104.FiveSet086.tested1
#print axioms Pack104.FiveSet086.tested1
#check Pack104.FiveSet086.core2
#print axioms Pack104.FiveSet086.core2
#check Pack104.FiveSet086.tested2
#print axioms Pack104.FiveSet086.tested2
#check Pack104.FiveSet086.core3
#print axioms Pack104.FiveSet086.core3
#check Pack104.FiveSet086.tested3
#print axioms Pack104.FiveSet086.tested3
#check Pack104.FiveSet086.core4
#print axioms Pack104.FiveSet086.core4
#check Pack104.FiveSet086.tested4
#print axioms Pack104.FiveSet086.tested4
#check Pack104.FiveSet086.proved
#print axioms Pack104.FiveSet086.proved
#check Pack104.FiveSet086.verified
#print axioms Pack104.FiveSet086.verified
#check Pack104.FiveSet087.core0
#print axioms Pack104.FiveSet087.core0
#check Pack104.FiveSet087.tested0
#print axioms Pack104.FiveSet087.tested0
#check Pack104.FiveSet087.core1
#print axioms Pack104.FiveSet087.core1
#check Pack104.FiveSet087.tested1
#print axioms Pack104.FiveSet087.tested1
#check Pack104.FiveSet087.core2
#print axioms Pack104.FiveSet087.core2
#check Pack104.FiveSet087.tested2
#print axioms Pack104.FiveSet087.tested2
#check Pack104.FiveSet087.core3
#print axioms Pack104.FiveSet087.core3
#check Pack104.FiveSet087.tested3
#print axioms Pack104.FiveSet087.tested3
#check Pack104.FiveSet087.core4
#print axioms Pack104.FiveSet087.core4
#check Pack104.FiveSet087.tested4
#print axioms Pack104.FiveSet087.tested4
#check Pack104.FiveSet087.proved
#print axioms Pack104.FiveSet087.proved
#check Pack104.FiveSet087.verified
#print axioms Pack104.FiveSet087.verified
#check Close105.PartFive07.verified
#print axioms Close105.PartFive07.verified
#check Pack104.FiveSet088.core0
#print axioms Pack104.FiveSet088.core0
#check Pack104.FiveSet088.tested0
#print axioms Pack104.FiveSet088.tested0
#check Pack104.FiveSet088.core1
#print axioms Pack104.FiveSet088.core1
#check Pack104.FiveSet088.tested1
#print axioms Pack104.FiveSet088.tested1
#check Pack104.FiveSet088.core2
#print axioms Pack104.FiveSet088.core2
#check Pack104.FiveSet088.tested2
#print axioms Pack104.FiveSet088.tested2
#check Pack104.FiveSet088.core3
#print axioms Pack104.FiveSet088.core3
#check Pack104.FiveSet088.tested3
#print axioms Pack104.FiveSet088.tested3
#check Pack104.FiveSet088.core4
#print axioms Pack104.FiveSet088.core4
#check Pack104.FiveSet088.tested4
#print axioms Pack104.FiveSet088.tested4
#check Pack104.FiveSet088.proved
#print axioms Pack104.FiveSet088.proved
#check Pack104.FiveSet088.verified
#print axioms Pack104.FiveSet088.verified
#check Pack104.FiveSet089.core0
#print axioms Pack104.FiveSet089.core0
#check Pack104.FiveSet089.tested0
#print axioms Pack104.FiveSet089.tested0
#check Pack104.FiveSet089.core1
#print axioms Pack104.FiveSet089.core1
#check Pack104.FiveSet089.tested1
#print axioms Pack104.FiveSet089.tested1
#check Pack104.FiveSet089.core2
#print axioms Pack104.FiveSet089.core2
#check Pack104.FiveSet089.tested2
#print axioms Pack104.FiveSet089.tested2
#check Pack104.FiveSet089.core3
#print axioms Pack104.FiveSet089.core3
#check Pack104.FiveSet089.tested3
#print axioms Pack104.FiveSet089.tested3
#check Pack104.FiveSet089.core4
#print axioms Pack104.FiveSet089.core4
#check Pack104.FiveSet089.tested4
#print axioms Pack104.FiveSet089.tested4
#check Pack104.FiveSet089.proved
#print axioms Pack104.FiveSet089.proved
#check Pack104.FiveSet089.verified
#print axioms Pack104.FiveSet089.verified
#check Pack104.FiveSet090.core0
#print axioms Pack104.FiveSet090.core0
#check Pack104.FiveSet090.tested0
#print axioms Pack104.FiveSet090.tested0
#check Pack104.FiveSet090.core1
#print axioms Pack104.FiveSet090.core1
#check Pack104.FiveSet090.tested1
#print axioms Pack104.FiveSet090.tested1
#check Pack104.FiveSet090.core2
#print axioms Pack104.FiveSet090.core2
#check Pack104.FiveSet090.tested2
#print axioms Pack104.FiveSet090.tested2
#check Pack104.FiveSet090.core3
#print axioms Pack104.FiveSet090.core3
#check Pack104.FiveSet090.tested3
#print axioms Pack104.FiveSet090.tested3
#check Pack104.FiveSet090.core4
#print axioms Pack104.FiveSet090.core4
#check Pack104.FiveSet090.tested4
#print axioms Pack104.FiveSet090.tested4
#check Pack104.FiveSet090.proved
#print axioms Pack104.FiveSet090.proved
#check Pack104.FiveSet090.verified
#print axioms Pack104.FiveSet090.verified
#check Pack104.FiveSet091.core0
#print axioms Pack104.FiveSet091.core0
#check Pack104.FiveSet091.tested0
#print axioms Pack104.FiveSet091.tested0
#check Pack104.FiveSet091.core1
#print axioms Pack104.FiveSet091.core1
#check Pack104.FiveSet091.tested1
#print axioms Pack104.FiveSet091.tested1
#check Pack104.FiveSet091.core2
#print axioms Pack104.FiveSet091.core2
#check Pack104.FiveSet091.tested2
#print axioms Pack104.FiveSet091.tested2
#check Pack104.FiveSet091.core3
#print axioms Pack104.FiveSet091.core3
#check Pack104.FiveSet091.tested3
#print axioms Pack104.FiveSet091.tested3
#check Pack104.FiveSet091.core4
#print axioms Pack104.FiveSet091.core4
#check Pack104.FiveSet091.tested4
#print axioms Pack104.FiveSet091.tested4
#check Pack104.FiveSet091.proved
#print axioms Pack104.FiveSet091.proved
#check Pack104.FiveSet091.verified
#print axioms Pack104.FiveSet091.verified
#check Pack104.FiveSet092.core0
#print axioms Pack104.FiveSet092.core0
#check Pack104.FiveSet092.tested0
#print axioms Pack104.FiveSet092.tested0
#check Pack104.FiveSet092.core1
#print axioms Pack104.FiveSet092.core1
#check Pack104.FiveSet092.tested1
#print axioms Pack104.FiveSet092.tested1
#check Pack104.FiveSet092.core2
#print axioms Pack104.FiveSet092.core2
#check Pack104.FiveSet092.tested2
#print axioms Pack104.FiveSet092.tested2
#check Pack104.FiveSet092.core3
#print axioms Pack104.FiveSet092.core3
#check Pack104.FiveSet092.tested3
#print axioms Pack104.FiveSet092.tested3
#check Pack104.FiveSet092.core4
#print axioms Pack104.FiveSet092.core4
#check Pack104.FiveSet092.tested4
#print axioms Pack104.FiveSet092.tested4
#check Pack104.FiveSet092.proved
#print axioms Pack104.FiveSet092.proved
#check Pack104.FiveSet092.verified
#print axioms Pack104.FiveSet092.verified
#check Pack104.FiveSet093.core0
#print axioms Pack104.FiveSet093.core0
#check Pack104.FiveSet093.tested0
#print axioms Pack104.FiveSet093.tested0
#check Pack104.FiveSet093.core1
#print axioms Pack104.FiveSet093.core1
#check Pack104.FiveSet093.tested1
#print axioms Pack104.FiveSet093.tested1
#check Pack104.FiveSet093.core2
#print axioms Pack104.FiveSet093.core2
#check Pack104.FiveSet093.tested2
#print axioms Pack104.FiveSet093.tested2
#check Pack104.FiveSet093.core3
#print axioms Pack104.FiveSet093.core3
#check Pack104.FiveSet093.tested3
#print axioms Pack104.FiveSet093.tested3
#check Pack104.FiveSet093.core4
#print axioms Pack104.FiveSet093.core4
#check Pack104.FiveSet093.tested4
#print axioms Pack104.FiveSet093.tested4
#check Pack104.FiveSet093.proved
#print axioms Pack104.FiveSet093.proved
#check Pack104.FiveSet093.verified
#print axioms Pack104.FiveSet093.verified
#check Pack104.FiveSet094.core0
#print axioms Pack104.FiveSet094.core0
#check Pack104.FiveSet094.tested0
#print axioms Pack104.FiveSet094.tested0
#check Pack104.FiveSet094.core1
#print axioms Pack104.FiveSet094.core1
#check Pack104.FiveSet094.tested1
#print axioms Pack104.FiveSet094.tested1
#check Pack104.FiveSet094.core2
#print axioms Pack104.FiveSet094.core2
#check Pack104.FiveSet094.tested2
#print axioms Pack104.FiveSet094.tested2
#check Pack104.FiveSet094.core3
#print axioms Pack104.FiveSet094.core3
#check Pack104.FiveSet094.tested3
#print axioms Pack104.FiveSet094.tested3
#check Pack104.FiveSet094.core4
#print axioms Pack104.FiveSet094.core4
#check Pack104.FiveSet094.tested4
#print axioms Pack104.FiveSet094.tested4
#check Pack104.FiveSet094.proved
#print axioms Pack104.FiveSet094.proved
#check Pack104.FiveSet094.verified
#print axioms Pack104.FiveSet094.verified
#check Pack104.FiveSet095.core0
#print axioms Pack104.FiveSet095.core0
#check Pack104.FiveSet095.tested0
#print axioms Pack104.FiveSet095.tested0
#check Pack104.FiveSet095.core1
#print axioms Pack104.FiveSet095.core1
#check Pack104.FiveSet095.tested1
#print axioms Pack104.FiveSet095.tested1
#check Pack104.FiveSet095.core2
#print axioms Pack104.FiveSet095.core2
#check Pack104.FiveSet095.tested2
#print axioms Pack104.FiveSet095.tested2
#check Pack104.FiveSet095.core3
#print axioms Pack104.FiveSet095.core3
#check Pack104.FiveSet095.tested3
#print axioms Pack104.FiveSet095.tested3
#check Pack104.FiveSet095.core4
#print axioms Pack104.FiveSet095.core4
#check Pack104.FiveSet095.tested4
#print axioms Pack104.FiveSet095.tested4
#check Pack104.FiveSet095.proved
#print axioms Pack104.FiveSet095.proved
#check Pack104.FiveSet095.verified
#print axioms Pack104.FiveSet095.verified
#check Pack104.FiveSet096.core0
#print axioms Pack104.FiveSet096.core0
#check Pack104.FiveSet096.tested0
#print axioms Pack104.FiveSet096.tested0
#check Pack104.FiveSet096.core1
#print axioms Pack104.FiveSet096.core1
#check Pack104.FiveSet096.tested1
#print axioms Pack104.FiveSet096.tested1
#check Pack104.FiveSet096.core2
#print axioms Pack104.FiveSet096.core2
#check Pack104.FiveSet096.tested2
#print axioms Pack104.FiveSet096.tested2
#check Pack104.FiveSet096.core3
#print axioms Pack104.FiveSet096.core3
#check Pack104.FiveSet096.tested3
#print axioms Pack104.FiveSet096.tested3
#check Pack104.FiveSet096.core4
#print axioms Pack104.FiveSet096.core4
#check Pack104.FiveSet096.tested4
#print axioms Pack104.FiveSet096.tested4
#check Pack104.FiveSet096.proved
#print axioms Pack104.FiveSet096.proved
#check Pack104.FiveSet096.verified
#print axioms Pack104.FiveSet096.verified
#check Pack104.FiveSet097.core0
#print axioms Pack104.FiveSet097.core0
#check Pack104.FiveSet097.tested0
#print axioms Pack104.FiveSet097.tested0
#check Pack104.FiveSet097.core1
#print axioms Pack104.FiveSet097.core1
#check Pack104.FiveSet097.tested1
#print axioms Pack104.FiveSet097.tested1
#check Pack104.FiveSet097.core2
#print axioms Pack104.FiveSet097.core2
#check Pack104.FiveSet097.tested2
#print axioms Pack104.FiveSet097.tested2
#check Pack104.FiveSet097.core3
#print axioms Pack104.FiveSet097.core3
#check Pack104.FiveSet097.tested3
#print axioms Pack104.FiveSet097.tested3
#check Pack104.FiveSet097.core4
#print axioms Pack104.FiveSet097.core4
#check Pack104.FiveSet097.tested4
#print axioms Pack104.FiveSet097.tested4
#check Pack104.FiveSet097.proved
#print axioms Pack104.FiveSet097.proved
#check Pack104.FiveSet097.verified
#print axioms Pack104.FiveSet097.verified
#check Pack104.FiveSet098.core0
#print axioms Pack104.FiveSet098.core0
#check Pack104.FiveSet098.tested0
#print axioms Pack104.FiveSet098.tested0
#check Pack104.FiveSet098.core1
#print axioms Pack104.FiveSet098.core1
#check Pack104.FiveSet098.tested1
#print axioms Pack104.FiveSet098.tested1
#check Pack104.FiveSet098.core2
#print axioms Pack104.FiveSet098.core2
#check Pack104.FiveSet098.tested2
#print axioms Pack104.FiveSet098.tested2
#check Pack104.FiveSet098.core3
#print axioms Pack104.FiveSet098.core3
#check Pack104.FiveSet098.tested3
#print axioms Pack104.FiveSet098.tested3
#check Pack104.FiveSet098.core4
#print axioms Pack104.FiveSet098.core4
#check Pack104.FiveSet098.tested4
#print axioms Pack104.FiveSet098.tested4
#check Pack104.FiveSet098.proved
#print axioms Pack104.FiveSet098.proved
#check Pack104.FiveSet098.verified
#print axioms Pack104.FiveSet098.verified
#check Close105.PartFive08.verified
#print axioms Close105.PartFive08.verified
#check Pack104.FiveSet099.core0
#print axioms Pack104.FiveSet099.core0
#check Pack104.FiveSet099.tested0
#print axioms Pack104.FiveSet099.tested0
#check Pack104.FiveSet099.core1
#print axioms Pack104.FiveSet099.core1
#check Pack104.FiveSet099.tested1
#print axioms Pack104.FiveSet099.tested1
#check Pack104.FiveSet099.core2
#print axioms Pack104.FiveSet099.core2
#check Pack104.FiveSet099.tested2
#print axioms Pack104.FiveSet099.tested2
#check Pack104.FiveSet099.core3
#print axioms Pack104.FiveSet099.core3
#check Pack104.FiveSet099.tested3
#print axioms Pack104.FiveSet099.tested3
#check Pack104.FiveSet099.core4
#print axioms Pack104.FiveSet099.core4
#check Pack104.FiveSet099.tested4
#print axioms Pack104.FiveSet099.tested4
#check Pack104.FiveSet099.proved
#print axioms Pack104.FiveSet099.proved
#check Pack104.FiveSet099.verified
#print axioms Pack104.FiveSet099.verified
#check Pack104.FiveSet100.core0
#print axioms Pack104.FiveSet100.core0
#check Pack104.FiveSet100.tested0
#print axioms Pack104.FiveSet100.tested0
#check Pack104.FiveSet100.core1
#print axioms Pack104.FiveSet100.core1
#check Pack104.FiveSet100.tested1
#print axioms Pack104.FiveSet100.tested1
#check Pack104.FiveSet100.core2
#print axioms Pack104.FiveSet100.core2
#check Pack104.FiveSet100.tested2
#print axioms Pack104.FiveSet100.tested2
#check Pack104.FiveSet100.core3
#print axioms Pack104.FiveSet100.core3
#check Pack104.FiveSet100.tested3
#print axioms Pack104.FiveSet100.tested3
#check Pack104.FiveSet100.core4
#print axioms Pack104.FiveSet100.core4
#check Pack104.FiveSet100.tested4
#print axioms Pack104.FiveSet100.tested4
#check Pack104.FiveSet100.proved
#print axioms Pack104.FiveSet100.proved
#check Pack104.FiveSet100.verified
#print axioms Pack104.FiveSet100.verified
#check Pack104.FiveSet101.core0
#print axioms Pack104.FiveSet101.core0
#check Pack104.FiveSet101.tested0
#print axioms Pack104.FiveSet101.tested0
#check Pack104.FiveSet101.core1
#print axioms Pack104.FiveSet101.core1
#check Pack104.FiveSet101.tested1
#print axioms Pack104.FiveSet101.tested1
#check Pack104.FiveSet101.core2
#print axioms Pack104.FiveSet101.core2
#check Pack104.FiveSet101.tested2
#print axioms Pack104.FiveSet101.tested2
#check Pack104.FiveSet101.core3
#print axioms Pack104.FiveSet101.core3
#check Pack104.FiveSet101.tested3
#print axioms Pack104.FiveSet101.tested3
#check Pack104.FiveSet101.core4
#print axioms Pack104.FiveSet101.core4
#check Pack104.FiveSet101.tested4
#print axioms Pack104.FiveSet101.tested4
#check Pack104.FiveSet101.proved
#print axioms Pack104.FiveSet101.proved
#check Pack104.FiveSet101.verified
#print axioms Pack104.FiveSet101.verified
#check Pack104.FiveSet102.core0
#print axioms Pack104.FiveSet102.core0
#check Pack104.FiveSet102.tested0
#print axioms Pack104.FiveSet102.tested0
#check Pack104.FiveSet102.core1
#print axioms Pack104.FiveSet102.core1
#check Pack104.FiveSet102.tested1
#print axioms Pack104.FiveSet102.tested1
#check Pack104.FiveSet102.core2
#print axioms Pack104.FiveSet102.core2
#check Pack104.FiveSet102.tested2
#print axioms Pack104.FiveSet102.tested2
#check Pack104.FiveSet102.core3
#print axioms Pack104.FiveSet102.core3
#check Pack104.FiveSet102.tested3
#print axioms Pack104.FiveSet102.tested3
#check Pack104.FiveSet102.core4
#print axioms Pack104.FiveSet102.core4
#check Pack104.FiveSet102.tested4
#print axioms Pack104.FiveSet102.tested4
#check Pack104.FiveSet102.proved
#print axioms Pack104.FiveSet102.proved
#check Pack104.FiveSet102.verified
#print axioms Pack104.FiveSet102.verified
#check Pack104.FiveSet103.core0
#print axioms Pack104.FiveSet103.core0
#check Pack104.FiveSet103.tested0
#print axioms Pack104.FiveSet103.tested0
#check Pack104.FiveSet103.core1
#print axioms Pack104.FiveSet103.core1
#check Pack104.FiveSet103.tested1
#print axioms Pack104.FiveSet103.tested1
#check Pack104.FiveSet103.core2
#print axioms Pack104.FiveSet103.core2
#check Pack104.FiveSet103.tested2
#print axioms Pack104.FiveSet103.tested2
#check Pack104.FiveSet103.core3
#print axioms Pack104.FiveSet103.core3
#check Pack104.FiveSet103.tested3
#print axioms Pack104.FiveSet103.tested3
#check Pack104.FiveSet103.core4
#print axioms Pack104.FiveSet103.core4
#check Pack104.FiveSet103.tested4
#print axioms Pack104.FiveSet103.tested4
#check Pack104.FiveSet103.proved
#print axioms Pack104.FiveSet103.proved
#check Pack104.FiveSet103.verified
#print axioms Pack104.FiveSet103.verified
#check Pack104.FiveSet104.core0
#print axioms Pack104.FiveSet104.core0
#check Pack104.FiveSet104.tested0
#print axioms Pack104.FiveSet104.tested0
#check Pack104.FiveSet104.core1
#print axioms Pack104.FiveSet104.core1
#check Pack104.FiveSet104.tested1
#print axioms Pack104.FiveSet104.tested1
#check Pack104.FiveSet104.core2
#print axioms Pack104.FiveSet104.core2
#check Pack104.FiveSet104.tested2
#print axioms Pack104.FiveSet104.tested2
#check Pack104.FiveSet104.core3
#print axioms Pack104.FiveSet104.core3
#check Pack104.FiveSet104.tested3
#print axioms Pack104.FiveSet104.tested3
#check Pack104.FiveSet104.core4
#print axioms Pack104.FiveSet104.core4
#check Pack104.FiveSet104.tested4
#print axioms Pack104.FiveSet104.tested4
#check Pack104.FiveSet104.proved
#print axioms Pack104.FiveSet104.proved
#check Pack104.FiveSet104.verified
#print axioms Pack104.FiveSet104.verified
#check Pack104.FiveSet105.core0
#print axioms Pack104.FiveSet105.core0
#check Pack104.FiveSet105.tested0
#print axioms Pack104.FiveSet105.tested0
#check Pack104.FiveSet105.core1
#print axioms Pack104.FiveSet105.core1
#check Pack104.FiveSet105.tested1
#print axioms Pack104.FiveSet105.tested1
#check Pack104.FiveSet105.core2
#print axioms Pack104.FiveSet105.core2
#check Pack104.FiveSet105.tested2
#print axioms Pack104.FiveSet105.tested2
#check Pack104.FiveSet105.core3
#print axioms Pack104.FiveSet105.core3
#check Pack104.FiveSet105.tested3
#print axioms Pack104.FiveSet105.tested3
#check Pack104.FiveSet105.core4
#print axioms Pack104.FiveSet105.core4
#check Pack104.FiveSet105.tested4
#print axioms Pack104.FiveSet105.tested4
#check Pack104.FiveSet105.proved
#print axioms Pack104.FiveSet105.proved
#check Pack104.FiveSet105.verified
#print axioms Pack104.FiveSet105.verified
#check Pack104.FiveSet106.core0
#print axioms Pack104.FiveSet106.core0
#check Pack104.FiveSet106.tested0
#print axioms Pack104.FiveSet106.tested0
#check Pack104.FiveSet106.core1
#print axioms Pack104.FiveSet106.core1
#check Pack104.FiveSet106.tested1
#print axioms Pack104.FiveSet106.tested1
#check Pack104.FiveSet106.core2
#print axioms Pack104.FiveSet106.core2
#check Pack104.FiveSet106.tested2
#print axioms Pack104.FiveSet106.tested2
#check Pack104.FiveSet106.core3
#print axioms Pack104.FiveSet106.core3
#check Pack104.FiveSet106.tested3
#print axioms Pack104.FiveSet106.tested3
#check Pack104.FiveSet106.core4
#print axioms Pack104.FiveSet106.core4
#check Pack104.FiveSet106.tested4
#print axioms Pack104.FiveSet106.tested4
#check Pack104.FiveSet106.proved
#print axioms Pack104.FiveSet106.proved
#check Pack104.FiveSet106.verified
#print axioms Pack104.FiveSet106.verified
#check Pack104.FiveSet107.core0
#print axioms Pack104.FiveSet107.core0
#check Pack104.FiveSet107.tested0
#print axioms Pack104.FiveSet107.tested0
#check Pack104.FiveSet107.core1
#print axioms Pack104.FiveSet107.core1
#check Pack104.FiveSet107.tested1
#print axioms Pack104.FiveSet107.tested1
#check Pack104.FiveSet107.core2
#print axioms Pack104.FiveSet107.core2
#check Pack104.FiveSet107.tested2
#print axioms Pack104.FiveSet107.tested2
#check Pack104.FiveSet107.core3
#print axioms Pack104.FiveSet107.core3
#check Pack104.FiveSet107.tested3
#print axioms Pack104.FiveSet107.tested3
#check Pack104.FiveSet107.core4
#print axioms Pack104.FiveSet107.core4
#check Pack104.FiveSet107.tested4
#print axioms Pack104.FiveSet107.tested4
#check Pack104.FiveSet107.proved
#print axioms Pack104.FiveSet107.proved
#check Pack104.FiveSet107.verified
#print axioms Pack104.FiveSet107.verified
#check Pack104.FiveSet108.core0
#print axioms Pack104.FiveSet108.core0
#check Pack104.FiveSet108.tested0
#print axioms Pack104.FiveSet108.tested0
#check Pack104.FiveSet108.core1
#print axioms Pack104.FiveSet108.core1
#check Pack104.FiveSet108.tested1
#print axioms Pack104.FiveSet108.tested1
#check Pack104.FiveSet108.core2
#print axioms Pack104.FiveSet108.core2
#check Pack104.FiveSet108.tested2
#print axioms Pack104.FiveSet108.tested2
#check Pack104.FiveSet108.core3
#print axioms Pack104.FiveSet108.core3
#check Pack104.FiveSet108.tested3
#print axioms Pack104.FiveSet108.tested3
#check Pack104.FiveSet108.core4
#print axioms Pack104.FiveSet108.core4
#check Pack104.FiveSet108.tested4
#print axioms Pack104.FiveSet108.tested4
#check Pack104.FiveSet108.proved
#print axioms Pack104.FiveSet108.proved
#check Pack104.FiveSet108.verified
#print axioms Pack104.FiveSet108.verified
#check Pack104.FiveSet109.core0
#print axioms Pack104.FiveSet109.core0
#check Pack104.FiveSet109.tested0
#print axioms Pack104.FiveSet109.tested0
#check Pack104.FiveSet109.core1
#print axioms Pack104.FiveSet109.core1
#check Pack104.FiveSet109.tested1
#print axioms Pack104.FiveSet109.tested1
#check Pack104.FiveSet109.core2
#print axioms Pack104.FiveSet109.core2
#check Pack104.FiveSet109.tested2
#print axioms Pack104.FiveSet109.tested2
#check Pack104.FiveSet109.core3
#print axioms Pack104.FiveSet109.core3
#check Pack104.FiveSet109.tested3
#print axioms Pack104.FiveSet109.tested3
#check Pack104.FiveSet109.core4
#print axioms Pack104.FiveSet109.core4
#check Pack104.FiveSet109.tested4
#print axioms Pack104.FiveSet109.tested4
#check Pack104.FiveSet109.proved
#print axioms Pack104.FiveSet109.proved
#check Pack104.FiveSet109.verified
#print axioms Pack104.FiveSet109.verified
#check Close105.PartFive09.verified
#print axioms Close105.PartFive09.verified
#check Close105.AddedRows.verified
#print axioms Close105.AddedRows.verified
#check Proposals.Eight10036.checked
#print axioms Proposals.Eight10036.checked
#check Proposals.Eight9838.checked
#print axioms Proposals.Eight9838.checked
#check Proposals.Eight9916.checked
#print axioms Proposals.Eight9916.checked
#check Proposals.Eight9924.checked
#print axioms Proposals.Eight9924.checked
#check Proposals.Eight10940.checked
#print axioms Proposals.Eight10940.checked
#check Proposals.Eight9915.checked
#print axioms Proposals.Eight9915.checked
#check Proposals.Eight10052.checked
#print axioms Proposals.Eight10052.checked
#check Proposals.Eight9872.checked
#print axioms Proposals.Eight9872.checked
#check Proposals.Eight10930.checked
#print axioms Proposals.Eight10930.checked
#check Proposals.Eight9864.checked
#print axioms Proposals.Eight9864.checked
#check Proposals.Eight10038.checked
#print axioms Proposals.Eight10038.checked
#check Close105.PartHot00.verified
#print axioms Close105.PartHot00.verified
#check Proposals.Eight10037.checked
#print axioms Proposals.Eight10037.checked
#check Proposals.Eight9840.checked
#print axioms Proposals.Eight9840.checked
#check Proposals.Eight9839.checked
#print axioms Proposals.Eight9839.checked
#check Proposals.Eight10092.checked
#print axioms Proposals.Eight10092.checked
#check Proposals.Eight10091.checked
#print axioms Proposals.Eight10091.checked
#check Proposals.Eight10987.checked
#print axioms Proposals.Eight10987.checked
#check Proposals.Eight9973.checked
#print axioms Proposals.Eight9973.checked
#check Proposals.Eight11011.checked
#print axioms Proposals.Eight11011.checked
#check Proposals.Eight10026.checked
#print axioms Proposals.Eight10026.checked
#check Proposals.Eight10911.checked
#print axioms Proposals.Eight10911.checked
#check Proposals.Eight9823.checked
#print axioms Proposals.Eight9823.checked
#check Close105.PartHot01.verified
#print axioms Close105.PartHot01.verified
#check Proposals.Eight9826.checked
#print axioms Proposals.Eight9826.checked
#check Proposals.Eight10933.checked
#print axioms Proposals.Eight10933.checked
#check Proposals.Eight9894.checked
#print axioms Proposals.Eight9894.checked
#check Proposals.Eight11021.checked
#print axioms Proposals.Eight11021.checked
#check Proposals.Eight10055.checked
#print axioms Proposals.Eight10055.checked
#check Proposals.Eight10054.checked
#print axioms Proposals.Eight10054.checked
#check Proposals.Eight9867.checked
#print axioms Proposals.Eight9867.checked
#check Proposals.Eight9866.checked
#print axioms Proposals.Eight9866.checked
#check Proposals.Eight11013.checked
#print axioms Proposals.Eight11013.checked
#check Proposals.Eight10030.checked
#print axioms Proposals.Eight10030.checked
#check Proposals.Eight10059.checked
#print axioms Proposals.Eight10059.checked
#check Close105.PartHot02.verified
#print axioms Close105.PartHot02.verified
#check Proposals.Eight10914.checked
#print axioms Proposals.Eight10914.checked
#check Proposals.Eight9832.checked
#print axioms Proposals.Eight9832.checked
#check Proposals.Eight10028.checked
#print axioms Proposals.Eight10028.checked
#check Proposals.Eight9874.checked
#print axioms Proposals.Eight9874.checked
#check Proposals.Eight10931.checked
#print axioms Proposals.Eight10931.checked
#check Proposals.Eight10027.checked
#print axioms Proposals.Eight10027.checked
#check Proposals.Eight9825.checked
#print axioms Proposals.Eight9825.checked
#check Proposals.Eight9830.checked
#print axioms Proposals.Eight9830.checked
#check Proposals.Eight9829.checked
#print axioms Proposals.Eight9829.checked
#check Proposals.Eight10912.checked
#print axioms Proposals.Eight10912.checked
#check Proposals.Eight9901.checked
#print axioms Proposals.Eight9901.checked
#check Close105.PartHot03.verified
#print axioms Close105.PartHot03.verified
#check Proposals.Eight10074.checked
#print axioms Proposals.Eight10074.checked
#check Proposals.Eight11027.checked
#print axioms Proposals.Eight11027.checked
#check Proposals.Eight10043.checked
#print axioms Proposals.Eight10043.checked
#check Proposals.Eight10042.checked
#print axioms Proposals.Eight10042.checked
#check Proposals.Eight9856.checked
#print axioms Proposals.Eight9856.checked
#check Proposals.Eight9824.checked
#print axioms Proposals.Eight9824.checked
#check Proposals.Eight11014.checked
#print axioms Proposals.Eight11014.checked
#check Proposals.Eight9855.checked
#print axioms Proposals.Eight9855.checked
#check Proposals.Eight10079.checked
#print axioms Proposals.Eight10079.checked
#check Proposals.Eight10032.checked
#print axioms Proposals.Eight10032.checked
#check Proposals.Eight10921.checked
#print axioms Proposals.Eight10921.checked
#check Close105.PartHot04.verified
#print axioms Close105.PartHot04.verified
#check Proposals.Eight9834.checked
#print axioms Proposals.Eight9834.checked
#check Proposals.Eight10934.checked
#print axioms Proposals.Eight10934.checked
#check Proposals.Eight9895.checked
#print axioms Proposals.Eight9895.checked
#check Proposals.Eight10936.checked
#print axioms Proposals.Eight10936.checked
#check Proposals.Eight9900.checked
#print axioms Proposals.Eight9900.checked
#check Proposals.Eight10053.checked
#print axioms Proposals.Eight10053.checked
#check Proposals.Eight10068.checked
#print axioms Proposals.Eight10068.checked
#check Proposals.Eight11025.checked
#print axioms Proposals.Eight11025.checked
#check Proposals.Eight9865.checked
#print axioms Proposals.Eight9865.checked
#check Proposals.Eight11486.checked
#print axioms Proposals.Eight11486.checked
#check Proposals.Eight9896.checked
#print axioms Proposals.Eight9896.checked
#check Close105.PartHot05.verified
#print axioms Close105.PartHot05.verified
#check Proposals.Eight11478.checked
#print axioms Proposals.Eight11478.checked
#check Proposals.Eight10704.checked
#print axioms Proposals.Eight10704.checked
#check Proposals.Eight10705.checked
#print axioms Proposals.Eight10705.checked
#check Proposals.Eight10583.checked
#print axioms Proposals.Eight10583.checked
#check Proposals.Eight10584.checked
#print axioms Proposals.Eight10584.checked
#check Proposals.Eight10109.checked
#print axioms Proposals.Eight10109.checked
#check Proposals.Eight11045.checked
#print axioms Proposals.Eight11045.checked
#check Proposals.Eight11480.checked
#print axioms Proposals.Eight11480.checked
#check Proposals.Eight10075.checked
#print axioms Proposals.Eight10075.checked
#check Proposals.Eight10069.checked
#print axioms Proposals.Eight10069.checked
#check Proposals.Eight10758.checked
#print axioms Proposals.Eight10758.checked
#check Close105.PartHot06.verified
#print axioms Close105.PartHot06.verified
#check Close105.FrequentRows.verified
#print axioms Close105.FrequentRows.verified
#check Pack104.SixSet000.core0
#print axioms Pack104.SixSet000.core0
#check Pack104.SixSet000.tested0
#print axioms Pack104.SixSet000.tested0
#check Pack104.SixSet000.core1
#print axioms Pack104.SixSet000.core1
#check Pack104.SixSet000.tested1
#print axioms Pack104.SixSet000.tested1
#check Pack104.SixSet000.proved
#print axioms Pack104.SixSet000.proved
#check Pack104.SixSet000.verified
#print axioms Pack104.SixSet000.verified
#check Pack104.SixSet001.core0
#print axioms Pack104.SixSet001.core0
#check Pack104.SixSet001.tested0
#print axioms Pack104.SixSet001.tested0
#check Pack104.SixSet001.core1
#print axioms Pack104.SixSet001.core1
#check Pack104.SixSet001.tested1
#print axioms Pack104.SixSet001.tested1
#check Pack104.SixSet001.proved
#print axioms Pack104.SixSet001.proved
#check Pack104.SixSet001.verified
#print axioms Pack104.SixSet001.verified
#check Pack104.SixSet002.core0
#print axioms Pack104.SixSet002.core0
#check Pack104.SixSet002.tested0
#print axioms Pack104.SixSet002.tested0
#check Pack104.SixSet002.core1
#print axioms Pack104.SixSet002.core1
#check Pack104.SixSet002.tested1
#print axioms Pack104.SixSet002.tested1
#check Pack104.SixSet002.proved
#print axioms Pack104.SixSet002.proved
#check Pack104.SixSet002.verified
#print axioms Pack104.SixSet002.verified
#check Pack104.SixSet003.core0
#print axioms Pack104.SixSet003.core0
#check Pack104.SixSet003.tested0
#print axioms Pack104.SixSet003.tested0
#check Pack104.SixSet003.core1
#print axioms Pack104.SixSet003.core1
#check Pack104.SixSet003.tested1
#print axioms Pack104.SixSet003.tested1
#check Pack104.SixSet003.proved
#print axioms Pack104.SixSet003.proved
#check Pack104.SixSet003.verified
#print axioms Pack104.SixSet003.verified
#check Pack104.SixSet004.core0
#print axioms Pack104.SixSet004.core0
#check Pack104.SixSet004.tested0
#print axioms Pack104.SixSet004.tested0
#check Pack104.SixSet004.core1
#print axioms Pack104.SixSet004.core1
#check Pack104.SixSet004.tested1
#print axioms Pack104.SixSet004.tested1
#check Pack104.SixSet004.proved
#print axioms Pack104.SixSet004.proved
#check Pack104.SixSet004.verified
#print axioms Pack104.SixSet004.verified
#check Pack104.SixSet005.core0
#print axioms Pack104.SixSet005.core0
#check Pack104.SixSet005.tested0
#print axioms Pack104.SixSet005.tested0
#check Pack104.SixSet005.core1
#print axioms Pack104.SixSet005.core1
#check Pack104.SixSet005.tested1
#print axioms Pack104.SixSet005.tested1
#check Pack104.SixSet005.proved
#print axioms Pack104.SixSet005.proved
#check Pack104.SixSet005.verified
#print axioms Pack104.SixSet005.verified
#check Pack104.SixSet006.core0
#print axioms Pack104.SixSet006.core0
#check Pack104.SixSet006.tested0
#print axioms Pack104.SixSet006.tested0
#check Pack104.SixSet006.core1
#print axioms Pack104.SixSet006.core1
#check Pack104.SixSet006.tested1
#print axioms Pack104.SixSet006.tested1
#check Pack104.SixSet006.proved
#print axioms Pack104.SixSet006.proved
#check Pack104.SixSet006.verified
#print axioms Pack104.SixSet006.verified
#check Pack104.SixSet007.core0
#print axioms Pack104.SixSet007.core0
#check Pack104.SixSet007.tested0
#print axioms Pack104.SixSet007.tested0
#check Pack104.SixSet007.core1
#print axioms Pack104.SixSet007.core1
#check Pack104.SixSet007.tested1
#print axioms Pack104.SixSet007.tested1
#check Pack104.SixSet007.proved
#print axioms Pack104.SixSet007.proved
#check Pack104.SixSet007.verified
#print axioms Pack104.SixSet007.verified
#check Pack104.SixSet008.core0
#print axioms Pack104.SixSet008.core0
#check Pack104.SixSet008.tested0
#print axioms Pack104.SixSet008.tested0
#check Pack104.SixSet008.core1
#print axioms Pack104.SixSet008.core1
#check Pack104.SixSet008.tested1
#print axioms Pack104.SixSet008.tested1
#check Pack104.SixSet008.proved
#print axioms Pack104.SixSet008.proved
#check Pack104.SixSet008.verified
#print axioms Pack104.SixSet008.verified
#check Pack104.SixSet009.core0
#print axioms Pack104.SixSet009.core0
#check Pack104.SixSet009.tested0
#print axioms Pack104.SixSet009.tested0
#check Pack104.SixSet009.core1
#print axioms Pack104.SixSet009.core1
#check Pack104.SixSet009.tested1
#print axioms Pack104.SixSet009.tested1
#check Pack104.SixSet009.proved
#print axioms Pack104.SixSet009.proved
#check Pack104.SixSet009.verified
#print axioms Pack104.SixSet009.verified
#check Close105.PartSix00.verified
#print axioms Close105.PartSix00.verified
#check Pack104.SixSet010.core0
#print axioms Pack104.SixSet010.core0
#check Pack104.SixSet010.tested0
#print axioms Pack104.SixSet010.tested0
#check Pack104.SixSet010.core1
#print axioms Pack104.SixSet010.core1
#check Pack104.SixSet010.tested1
#print axioms Pack104.SixSet010.tested1
#check Pack104.SixSet010.proved
#print axioms Pack104.SixSet010.proved
#check Pack104.SixSet010.verified
#print axioms Pack104.SixSet010.verified
#check Pack104.SixSet011.core0
#print axioms Pack104.SixSet011.core0
#check Pack104.SixSet011.tested0
#print axioms Pack104.SixSet011.tested0
#check Pack104.SixSet011.core1
#print axioms Pack104.SixSet011.core1
#check Pack104.SixSet011.tested1
#print axioms Pack104.SixSet011.tested1
#check Pack104.SixSet011.proved
#print axioms Pack104.SixSet011.proved
#check Pack104.SixSet011.verified
#print axioms Pack104.SixSet011.verified
#check Pack104.SixSet012.core0
#print axioms Pack104.SixSet012.core0
#check Pack104.SixSet012.tested0
#print axioms Pack104.SixSet012.tested0
#check Pack104.SixSet012.core1
#print axioms Pack104.SixSet012.core1
#check Pack104.SixSet012.tested1
#print axioms Pack104.SixSet012.tested1
#check Pack104.SixSet012.proved
#print axioms Pack104.SixSet012.proved
#check Pack104.SixSet012.verified
#print axioms Pack104.SixSet012.verified
#check Pack104.SixSet013.core0
#print axioms Pack104.SixSet013.core0
#check Pack104.SixSet013.tested0
#print axioms Pack104.SixSet013.tested0
#check Pack104.SixSet013.core1
#print axioms Pack104.SixSet013.core1
#check Pack104.SixSet013.tested1
#print axioms Pack104.SixSet013.tested1
#check Pack104.SixSet013.proved
#print axioms Pack104.SixSet013.proved
#check Pack104.SixSet013.verified
#print axioms Pack104.SixSet013.verified
#check Pack104.SixSet014.core0
#print axioms Pack104.SixSet014.core0
#check Pack104.SixSet014.tested0
#print axioms Pack104.SixSet014.tested0
#check Pack104.SixSet014.core1
#print axioms Pack104.SixSet014.core1
#check Pack104.SixSet014.tested1
#print axioms Pack104.SixSet014.tested1
#check Pack104.SixSet014.proved
#print axioms Pack104.SixSet014.proved
#check Pack104.SixSet014.verified
#print axioms Pack104.SixSet014.verified
#check Pack104.SixSet015.core0
#print axioms Pack104.SixSet015.core0
#check Pack104.SixSet015.tested0
#print axioms Pack104.SixSet015.tested0
#check Pack104.SixSet015.core1
#print axioms Pack104.SixSet015.core1
#check Pack104.SixSet015.tested1
#print axioms Pack104.SixSet015.tested1
#check Pack104.SixSet015.proved
#print axioms Pack104.SixSet015.proved
#check Pack104.SixSet015.verified
#print axioms Pack104.SixSet015.verified
#check Pack104.SixSet016.core0
#print axioms Pack104.SixSet016.core0
#check Pack104.SixSet016.tested0
#print axioms Pack104.SixSet016.tested0
#check Pack104.SixSet016.core1
#print axioms Pack104.SixSet016.core1
#check Pack104.SixSet016.tested1
#print axioms Pack104.SixSet016.tested1
#check Pack104.SixSet016.proved
#print axioms Pack104.SixSet016.proved
#check Pack104.SixSet016.verified
#print axioms Pack104.SixSet016.verified
#check Pack104.SixSet017.core0
#print axioms Pack104.SixSet017.core0
#check Pack104.SixSet017.tested0
#print axioms Pack104.SixSet017.tested0
#check Pack104.SixSet017.core1
#print axioms Pack104.SixSet017.core1
#check Pack104.SixSet017.tested1
#print axioms Pack104.SixSet017.tested1
#check Pack104.SixSet017.proved
#print axioms Pack104.SixSet017.proved
#check Pack104.SixSet017.verified
#print axioms Pack104.SixSet017.verified
#check Pack104.SixSet018.core0
#print axioms Pack104.SixSet018.core0
#check Pack104.SixSet018.tested0
#print axioms Pack104.SixSet018.tested0
#check Pack104.SixSet018.core1
#print axioms Pack104.SixSet018.core1
#check Pack104.SixSet018.tested1
#print axioms Pack104.SixSet018.tested1
#check Pack104.SixSet018.proved
#print axioms Pack104.SixSet018.proved
#check Pack104.SixSet018.verified
#print axioms Pack104.SixSet018.verified
#check Pack104.SixSet019.core0
#print axioms Pack104.SixSet019.core0
#check Pack104.SixSet019.tested0
#print axioms Pack104.SixSet019.tested0
#check Pack104.SixSet019.core1
#print axioms Pack104.SixSet019.core1
#check Pack104.SixSet019.tested1
#print axioms Pack104.SixSet019.tested1
#check Pack104.SixSet019.proved
#print axioms Pack104.SixSet019.proved
#check Pack104.SixSet019.verified
#print axioms Pack104.SixSet019.verified
#check Close105.PartSix01.verified
#print axioms Close105.PartSix01.verified
#check Pack104.SixSet020.core0
#print axioms Pack104.SixSet020.core0
#check Pack104.SixSet020.tested0
#print axioms Pack104.SixSet020.tested0
#check Pack104.SixSet020.proved
#print axioms Pack104.SixSet020.proved
#check Pack104.SixSet020.verified
#print axioms Pack104.SixSet020.verified
#check Pack104.SixSet100.core0
#print axioms Pack104.SixSet100.core0
#check Pack104.SixSet100.tested0
#print axioms Pack104.SixSet100.tested0
#check Pack104.SixSet100.core1
#print axioms Pack104.SixSet100.core1
#check Pack104.SixSet100.tested1
#print axioms Pack104.SixSet100.tested1
#check Pack104.SixSet100.proved
#print axioms Pack104.SixSet100.proved
#check Pack104.SixSet100.verified
#print axioms Pack104.SixSet100.verified
#check Pack104.SixSet101.core0
#print axioms Pack104.SixSet101.core0
#check Pack104.SixSet101.tested0
#print axioms Pack104.SixSet101.tested0
#check Pack104.SixSet101.core1
#print axioms Pack104.SixSet101.core1
#check Pack104.SixSet101.tested1
#print axioms Pack104.SixSet101.tested1
#check Pack104.SixSet101.proved
#print axioms Pack104.SixSet101.proved
#check Pack104.SixSet101.verified
#print axioms Pack104.SixSet101.verified
#check Pack104.SixSet102.core0
#print axioms Pack104.SixSet102.core0
#check Pack104.SixSet102.tested0
#print axioms Pack104.SixSet102.tested0
#check Pack104.SixSet102.core1
#print axioms Pack104.SixSet102.core1
#check Pack104.SixSet102.tested1
#print axioms Pack104.SixSet102.tested1
#check Pack104.SixSet102.proved
#print axioms Pack104.SixSet102.proved
#check Pack104.SixSet102.verified
#print axioms Pack104.SixSet102.verified
#check Pack104.SixSet103.core0
#print axioms Pack104.SixSet103.core0
#check Pack104.SixSet103.tested0
#print axioms Pack104.SixSet103.tested0
#check Pack104.SixSet103.core1
#print axioms Pack104.SixSet103.core1
#check Pack104.SixSet103.tested1
#print axioms Pack104.SixSet103.tested1
#check Pack104.SixSet103.proved
#print axioms Pack104.SixSet103.proved
#check Pack104.SixSet103.verified
#print axioms Pack104.SixSet103.verified
#check Pack104.SixSet104.core0
#print axioms Pack104.SixSet104.core0
#check Pack104.SixSet104.tested0
#print axioms Pack104.SixSet104.tested0
#check Pack104.SixSet104.core1
#print axioms Pack104.SixSet104.core1
#check Pack104.SixSet104.tested1
#print axioms Pack104.SixSet104.tested1
#check Pack104.SixSet104.proved
#print axioms Pack104.SixSet104.proved
#check Pack104.SixSet104.verified
#print axioms Pack104.SixSet104.verified
#check Pack104.SixSet105.core0
#print axioms Pack104.SixSet105.core0
#check Pack104.SixSet105.tested0
#print axioms Pack104.SixSet105.tested0
#check Pack104.SixSet105.core1
#print axioms Pack104.SixSet105.core1
#check Pack104.SixSet105.tested1
#print axioms Pack104.SixSet105.tested1
#check Pack104.SixSet105.proved
#print axioms Pack104.SixSet105.proved
#check Pack104.SixSet105.verified
#print axioms Pack104.SixSet105.verified
#check Pack104.SixSet106.core0
#print axioms Pack104.SixSet106.core0
#check Pack104.SixSet106.tested0
#print axioms Pack104.SixSet106.tested0
#check Pack104.SixSet106.core1
#print axioms Pack104.SixSet106.core1
#check Pack104.SixSet106.tested1
#print axioms Pack104.SixSet106.tested1
#check Pack104.SixSet106.proved
#print axioms Pack104.SixSet106.proved
#check Pack104.SixSet106.verified
#print axioms Pack104.SixSet106.verified
#check Pack104.SixSet107.core0
#print axioms Pack104.SixSet107.core0
#check Pack104.SixSet107.tested0
#print axioms Pack104.SixSet107.tested0
#check Pack104.SixSet107.core1
#print axioms Pack104.SixSet107.core1
#check Pack104.SixSet107.tested1
#print axioms Pack104.SixSet107.tested1
#check Pack104.SixSet107.proved
#print axioms Pack104.SixSet107.proved
#check Pack104.SixSet107.verified
#print axioms Pack104.SixSet107.verified
#check Pack104.SixSet108.core0
#print axioms Pack104.SixSet108.core0
#check Pack104.SixSet108.tested0
#print axioms Pack104.SixSet108.tested0
#check Pack104.SixSet108.core1
#print axioms Pack104.SixSet108.core1
#check Pack104.SixSet108.tested1
#print axioms Pack104.SixSet108.tested1
#check Pack104.SixSet108.proved
#print axioms Pack104.SixSet108.proved
#check Pack104.SixSet108.verified
#print axioms Pack104.SixSet108.verified
#check Close105.PartSix02.verified
#print axioms Close105.PartSix02.verified
#check Pack104.SixSet109.core0
#print axioms Pack104.SixSet109.core0
#check Pack104.SixSet109.tested0
#print axioms Pack104.SixSet109.tested0
#check Pack104.SixSet109.core1
#print axioms Pack104.SixSet109.core1
#check Pack104.SixSet109.tested1
#print axioms Pack104.SixSet109.tested1
#check Pack104.SixSet109.proved
#print axioms Pack104.SixSet109.proved
#check Pack104.SixSet109.verified
#print axioms Pack104.SixSet109.verified
#check Pack104.SixSet110.core0
#print axioms Pack104.SixSet110.core0
#check Pack104.SixSet110.tested0
#print axioms Pack104.SixSet110.tested0
#check Pack104.SixSet110.core1
#print axioms Pack104.SixSet110.core1
#check Pack104.SixSet110.tested1
#print axioms Pack104.SixSet110.tested1
#check Pack104.SixSet110.proved
#print axioms Pack104.SixSet110.proved
#check Pack104.SixSet110.verified
#print axioms Pack104.SixSet110.verified
#check Pack104.SixSet111.core0
#print axioms Pack104.SixSet111.core0
#check Pack104.SixSet111.tested0
#print axioms Pack104.SixSet111.tested0
#check Pack104.SixSet111.core1
#print axioms Pack104.SixSet111.core1
#check Pack104.SixSet111.tested1
#print axioms Pack104.SixSet111.tested1
#check Pack104.SixSet111.proved
#print axioms Pack104.SixSet111.proved
#check Pack104.SixSet111.verified
#print axioms Pack104.SixSet111.verified
#check Pack104.SixSet112.core0
#print axioms Pack104.SixSet112.core0
#check Pack104.SixSet112.tested0
#print axioms Pack104.SixSet112.tested0
#check Pack104.SixSet112.proved
#print axioms Pack104.SixSet112.proved
#check Pack104.SixSet112.verified
#print axioms Pack104.SixSet112.verified
#check Pack104.SixSet200.core0
#print axioms Pack104.SixSet200.core0
#check Pack104.SixSet200.tested0
#print axioms Pack104.SixSet200.tested0
#check Pack104.SixSet200.core1
#print axioms Pack104.SixSet200.core1
#check Pack104.SixSet200.tested1
#print axioms Pack104.SixSet200.tested1
#check Pack104.SixSet200.proved
#print axioms Pack104.SixSet200.proved
#check Pack104.SixSet200.verified
#print axioms Pack104.SixSet200.verified
#check Pack104.SixSet201.core0
#print axioms Pack104.SixSet201.core0
#check Pack104.SixSet201.tested0
#print axioms Pack104.SixSet201.tested0
#check Pack104.SixSet201.core1
#print axioms Pack104.SixSet201.core1
#check Pack104.SixSet201.tested1
#print axioms Pack104.SixSet201.tested1
#check Pack104.SixSet201.proved
#print axioms Pack104.SixSet201.proved
#check Pack104.SixSet201.verified
#print axioms Pack104.SixSet201.verified
#check Pack104.SixSet202.core0
#print axioms Pack104.SixSet202.core0
#check Pack104.SixSet202.tested0
#print axioms Pack104.SixSet202.tested0
#check Pack104.SixSet202.core1
#print axioms Pack104.SixSet202.core1
#check Pack104.SixSet202.tested1
#print axioms Pack104.SixSet202.tested1
#check Pack104.SixSet202.proved
#print axioms Pack104.SixSet202.proved
#check Pack104.SixSet202.verified
#print axioms Pack104.SixSet202.verified
#check Pack104.SixSet203.core0
#print axioms Pack104.SixSet203.core0
#check Pack104.SixSet203.tested0
#print axioms Pack104.SixSet203.tested0
#check Pack104.SixSet203.core1
#print axioms Pack104.SixSet203.core1
#check Pack104.SixSet203.tested1
#print axioms Pack104.SixSet203.tested1
#check Pack104.SixSet203.proved
#print axioms Pack104.SixSet203.proved
#check Pack104.SixSet203.verified
#print axioms Pack104.SixSet203.verified
#check Pack104.SixSet204.core0
#print axioms Pack104.SixSet204.core0
#check Pack104.SixSet204.tested0
#print axioms Pack104.SixSet204.tested0
#check Pack104.SixSet204.core1
#print axioms Pack104.SixSet204.core1
#check Pack104.SixSet204.tested1
#print axioms Pack104.SixSet204.tested1
#check Pack104.SixSet204.proved
#print axioms Pack104.SixSet204.proved
#check Pack104.SixSet204.verified
#print axioms Pack104.SixSet204.verified
#check Pack104.SixSet205.core0
#print axioms Pack104.SixSet205.core0
#check Pack104.SixSet205.tested0
#print axioms Pack104.SixSet205.tested0
#check Pack104.SixSet205.core1
#print axioms Pack104.SixSet205.core1
#check Pack104.SixSet205.tested1
#print axioms Pack104.SixSet205.tested1
#check Pack104.SixSet205.proved
#print axioms Pack104.SixSet205.proved
#check Pack104.SixSet205.verified
#print axioms Pack104.SixSet205.verified
#check Close105.PartSix03.verified
#print axioms Close105.PartSix03.verified
#check Pack104.SixSet206.core0
#print axioms Pack104.SixSet206.core0
#check Pack104.SixSet206.tested0
#print axioms Pack104.SixSet206.tested0
#check Pack104.SixSet206.core1
#print axioms Pack104.SixSet206.core1
#check Pack104.SixSet206.tested1
#print axioms Pack104.SixSet206.tested1
#check Pack104.SixSet206.proved
#print axioms Pack104.SixSet206.proved
#check Pack104.SixSet206.verified
#print axioms Pack104.SixSet206.verified
#check Pack104.SixSet207.core0
#print axioms Pack104.SixSet207.core0
#check Pack104.SixSet207.tested0
#print axioms Pack104.SixSet207.tested0
#check Pack104.SixSet207.core1
#print axioms Pack104.SixSet207.core1
#check Pack104.SixSet207.tested1
#print axioms Pack104.SixSet207.tested1
#check Pack104.SixSet207.proved
#print axioms Pack104.SixSet207.proved
#check Pack104.SixSet207.verified
#print axioms Pack104.SixSet207.verified
#check Pack104.SixSet208.core0
#print axioms Pack104.SixSet208.core0
#check Pack104.SixSet208.tested0
#print axioms Pack104.SixSet208.tested0
#check Pack104.SixSet208.core1
#print axioms Pack104.SixSet208.core1
#check Pack104.SixSet208.tested1
#print axioms Pack104.SixSet208.tested1
#check Pack104.SixSet208.proved
#print axioms Pack104.SixSet208.proved
#check Pack104.SixSet208.verified
#print axioms Pack104.SixSet208.verified
#check Pack104.SixSet209.core0
#print axioms Pack104.SixSet209.core0
#check Pack104.SixSet209.tested0
#print axioms Pack104.SixSet209.tested0
#check Pack104.SixSet209.core1
#print axioms Pack104.SixSet209.core1
#check Pack104.SixSet209.tested1
#print axioms Pack104.SixSet209.tested1
#check Pack104.SixSet209.proved
#print axioms Pack104.SixSet209.proved
#check Pack104.SixSet209.verified
#print axioms Pack104.SixSet209.verified
#check Pack104.SixSet210.core0
#print axioms Pack104.SixSet210.core0
#check Pack104.SixSet210.tested0
#print axioms Pack104.SixSet210.tested0
#check Pack104.SixSet210.core1
#print axioms Pack104.SixSet210.core1
#check Pack104.SixSet210.tested1
#print axioms Pack104.SixSet210.tested1
#check Pack104.SixSet210.proved
#print axioms Pack104.SixSet210.proved
#check Pack104.SixSet210.verified
#print axioms Pack104.SixSet210.verified
#check Pack104.SixSet211.core0
#print axioms Pack104.SixSet211.core0
#check Pack104.SixSet211.tested0
#print axioms Pack104.SixSet211.tested0
#check Pack104.SixSet211.core1
#print axioms Pack104.SixSet211.core1
#check Pack104.SixSet211.tested1
#print axioms Pack104.SixSet211.tested1
#check Pack104.SixSet211.proved
#print axioms Pack104.SixSet211.proved
#check Pack104.SixSet211.verified
#print axioms Pack104.SixSet211.verified
#check Pack104.SixSet212.core0
#print axioms Pack104.SixSet212.core0
#check Pack104.SixSet212.tested0
#print axioms Pack104.SixSet212.tested0
#check Pack104.SixSet212.core1
#print axioms Pack104.SixSet212.core1
#check Pack104.SixSet212.tested1
#print axioms Pack104.SixSet212.tested1
#check Pack104.SixSet212.proved
#print axioms Pack104.SixSet212.proved
#check Pack104.SixSet212.verified
#print axioms Pack104.SixSet212.verified
#check Pack104.SixSet213.core0
#print axioms Pack104.SixSet213.core0
#check Pack104.SixSet213.tested0
#print axioms Pack104.SixSet213.tested0
#check Pack104.SixSet213.core1
#print axioms Pack104.SixSet213.core1
#check Pack104.SixSet213.tested1
#print axioms Pack104.SixSet213.tested1
#check Pack104.SixSet213.proved
#print axioms Pack104.SixSet213.proved
#check Pack104.SixSet213.verified
#print axioms Pack104.SixSet213.verified
#check Pack104.SixSet214.core0
#print axioms Pack104.SixSet214.core0
#check Pack104.SixSet214.tested0
#print axioms Pack104.SixSet214.tested0
#check Pack104.SixSet214.core1
#print axioms Pack104.SixSet214.core1
#check Pack104.SixSet214.tested1
#print axioms Pack104.SixSet214.tested1
#check Pack104.SixSet214.proved
#print axioms Pack104.SixSet214.proved
#check Pack104.SixSet214.verified
#print axioms Pack104.SixSet214.verified
#check Pack104.SixSet215.core0
#print axioms Pack104.SixSet215.core0
#check Pack104.SixSet215.tested0
#print axioms Pack104.SixSet215.tested0
#check Pack104.SixSet215.core1
#print axioms Pack104.SixSet215.core1
#check Pack104.SixSet215.tested1
#print axioms Pack104.SixSet215.tested1
#check Pack104.SixSet215.proved
#print axioms Pack104.SixSet215.proved
#check Pack104.SixSet215.verified
#print axioms Pack104.SixSet215.verified
#check Close105.PartSix04.verified
#print axioms Close105.PartSix04.verified
#check Pack104.SixSet216.core0
#print axioms Pack104.SixSet216.core0
#check Pack104.SixSet216.tested0
#print axioms Pack104.SixSet216.tested0
#check Pack104.SixSet216.core1
#print axioms Pack104.SixSet216.core1
#check Pack104.SixSet216.tested1
#print axioms Pack104.SixSet216.tested1
#check Pack104.SixSet216.proved
#print axioms Pack104.SixSet216.proved
#check Pack104.SixSet216.verified
#print axioms Pack104.SixSet216.verified
#check Pack104.SixSet217.core0
#print axioms Pack104.SixSet217.core0
#check Pack104.SixSet217.tested0
#print axioms Pack104.SixSet217.tested0
#check Pack104.SixSet217.core1
#print axioms Pack104.SixSet217.core1
#check Pack104.SixSet217.tested1
#print axioms Pack104.SixSet217.tested1
#check Pack104.SixSet217.proved
#print axioms Pack104.SixSet217.proved
#check Pack104.SixSet217.verified
#print axioms Pack104.SixSet217.verified
#check Pack104.SixSet218.core0
#print axioms Pack104.SixSet218.core0
#check Pack104.SixSet218.tested0
#print axioms Pack104.SixSet218.tested0
#check Pack104.SixSet218.core1
#print axioms Pack104.SixSet218.core1
#check Pack104.SixSet218.tested1
#print axioms Pack104.SixSet218.tested1
#check Pack104.SixSet218.proved
#print axioms Pack104.SixSet218.proved
#check Pack104.SixSet218.verified
#print axioms Pack104.SixSet218.verified
#check Pack104.SixSet219.core0
#print axioms Pack104.SixSet219.core0
#check Pack104.SixSet219.tested0
#print axioms Pack104.SixSet219.tested0
#check Pack104.SixSet219.core1
#print axioms Pack104.SixSet219.core1
#check Pack104.SixSet219.tested1
#print axioms Pack104.SixSet219.tested1
#check Pack104.SixSet219.proved
#print axioms Pack104.SixSet219.proved
#check Pack104.SixSet219.verified
#print axioms Pack104.SixSet219.verified
#check Pack104.SixSet220.core0
#print axioms Pack104.SixSet220.core0
#check Pack104.SixSet220.tested0
#print axioms Pack104.SixSet220.tested0
#check Pack104.SixSet220.core1
#print axioms Pack104.SixSet220.core1
#check Pack104.SixSet220.tested1
#print axioms Pack104.SixSet220.tested1
#check Pack104.SixSet220.proved
#print axioms Pack104.SixSet220.proved
#check Pack104.SixSet220.verified
#print axioms Pack104.SixSet220.verified
#check Pack104.SixSet221.core0
#print axioms Pack104.SixSet221.core0
#check Pack104.SixSet221.tested0
#print axioms Pack104.SixSet221.tested0
#check Pack104.SixSet221.core1
#print axioms Pack104.SixSet221.core1
#check Pack104.SixSet221.tested1
#print axioms Pack104.SixSet221.tested1
#check Pack104.SixSet221.proved
#print axioms Pack104.SixSet221.proved
#check Pack104.SixSet221.verified
#print axioms Pack104.SixSet221.verified
#check Pack104.SixSet222.core0
#print axioms Pack104.SixSet222.core0
#check Pack104.SixSet222.tested0
#print axioms Pack104.SixSet222.tested0
#check Pack104.SixSet222.core1
#print axioms Pack104.SixSet222.core1
#check Pack104.SixSet222.tested1
#print axioms Pack104.SixSet222.tested1
#check Pack104.SixSet222.proved
#print axioms Pack104.SixSet222.proved
#check Pack104.SixSet222.verified
#print axioms Pack104.SixSet222.verified
#check Pack104.SixSet223.core0
#print axioms Pack104.SixSet223.core0
#check Pack104.SixSet223.tested0
#print axioms Pack104.SixSet223.tested0
#check Pack104.SixSet223.core1
#print axioms Pack104.SixSet223.core1
#check Pack104.SixSet223.tested1
#print axioms Pack104.SixSet223.tested1
#check Pack104.SixSet223.proved
#print axioms Pack104.SixSet223.proved
#check Pack104.SixSet223.verified
#print axioms Pack104.SixSet223.verified
#check Pack104.SixSet224.core0
#print axioms Pack104.SixSet224.core0
#check Pack104.SixSet224.tested0
#print axioms Pack104.SixSet224.tested0
#check Pack104.SixSet224.core1
#print axioms Pack104.SixSet224.core1
#check Pack104.SixSet224.tested1
#print axioms Pack104.SixSet224.tested1
#check Pack104.SixSet224.proved
#print axioms Pack104.SixSet224.proved
#check Pack104.SixSet224.verified
#print axioms Pack104.SixSet224.verified
#check Pack104.SixSet225.core0
#print axioms Pack104.SixSet225.core0
#check Pack104.SixSet225.tested0
#print axioms Pack104.SixSet225.tested0
#check Pack104.SixSet225.proved
#print axioms Pack104.SixSet225.proved
#check Pack104.SixSet225.verified
#print axioms Pack104.SixSet225.verified
#check Close105.PartSix05.verified
#print axioms Close105.PartSix05.verified
#check Pack104.SixSet300.core0
#print axioms Pack104.SixSet300.core0
#check Pack104.SixSet300.tested0
#print axioms Pack104.SixSet300.tested0
#check Pack104.SixSet300.core1
#print axioms Pack104.SixSet300.core1
#check Pack104.SixSet300.tested1
#print axioms Pack104.SixSet300.tested1
#check Pack104.SixSet300.proved
#print axioms Pack104.SixSet300.proved
#check Pack104.SixSet300.verified
#print axioms Pack104.SixSet300.verified
#check Pack104.SixSet301.core0
#print axioms Pack104.SixSet301.core0
#check Pack104.SixSet301.tested0
#print axioms Pack104.SixSet301.tested0
#check Pack104.SixSet301.core1
#print axioms Pack104.SixSet301.core1
#check Pack104.SixSet301.tested1
#print axioms Pack104.SixSet301.tested1
#check Pack104.SixSet301.proved
#print axioms Pack104.SixSet301.proved
#check Pack104.SixSet301.verified
#print axioms Pack104.SixSet301.verified
#check Pack104.SixSet302.core0
#print axioms Pack104.SixSet302.core0
#check Pack104.SixSet302.tested0
#print axioms Pack104.SixSet302.tested0
#check Pack104.SixSet302.core1
#print axioms Pack104.SixSet302.core1
#check Pack104.SixSet302.tested1
#print axioms Pack104.SixSet302.tested1
#check Pack104.SixSet302.proved
#print axioms Pack104.SixSet302.proved
#check Pack104.SixSet302.verified
#print axioms Pack104.SixSet302.verified
#check Pack104.SixSet303.core0
#print axioms Pack104.SixSet303.core0
#check Pack104.SixSet303.tested0
#print axioms Pack104.SixSet303.tested0
#check Pack104.SixSet303.core1
#print axioms Pack104.SixSet303.core1
#check Pack104.SixSet303.tested1
#print axioms Pack104.SixSet303.tested1
#check Pack104.SixSet303.proved
#print axioms Pack104.SixSet303.proved
#check Pack104.SixSet303.verified
#print axioms Pack104.SixSet303.verified
#check Pack104.SixSet304.core0
#print axioms Pack104.SixSet304.core0
#check Pack104.SixSet304.tested0
#print axioms Pack104.SixSet304.tested0
#check Pack104.SixSet304.core1
#print axioms Pack104.SixSet304.core1
#check Pack104.SixSet304.tested1
#print axioms Pack104.SixSet304.tested1
#check Pack104.SixSet304.proved
#print axioms Pack104.SixSet304.proved
#check Pack104.SixSet304.verified
#print axioms Pack104.SixSet304.verified
#check Pack104.SixSet305.core0
#print axioms Pack104.SixSet305.core0
#check Pack104.SixSet305.tested0
#print axioms Pack104.SixSet305.tested0
#check Pack104.SixSet305.core1
#print axioms Pack104.SixSet305.core1
#check Pack104.SixSet305.tested1
#print axioms Pack104.SixSet305.tested1
#check Pack104.SixSet305.proved
#print axioms Pack104.SixSet305.proved
#check Pack104.SixSet305.verified
#print axioms Pack104.SixSet305.verified
#check Pack104.SixSet306.core0
#print axioms Pack104.SixSet306.core0
#check Pack104.SixSet306.tested0
#print axioms Pack104.SixSet306.tested0
#check Pack104.SixSet306.core1
#print axioms Pack104.SixSet306.core1
#check Pack104.SixSet306.tested1
#print axioms Pack104.SixSet306.tested1
#check Pack104.SixSet306.proved
#print axioms Pack104.SixSet306.proved
#check Pack104.SixSet306.verified
#print axioms Pack104.SixSet306.verified
#check Pack104.SixSet307.core0
#print axioms Pack104.SixSet307.core0
#check Pack104.SixSet307.tested0
#print axioms Pack104.SixSet307.tested0
#check Pack104.SixSet307.core1
#print axioms Pack104.SixSet307.core1
#check Pack104.SixSet307.tested1
#print axioms Pack104.SixSet307.tested1
#check Pack104.SixSet307.proved
#print axioms Pack104.SixSet307.proved
#check Pack104.SixSet307.verified
#print axioms Pack104.SixSet307.verified
#check Pack104.SixSet308.core0
#print axioms Pack104.SixSet308.core0
#check Pack104.SixSet308.tested0
#print axioms Pack104.SixSet308.tested0
#check Pack104.SixSet308.core1
#print axioms Pack104.SixSet308.core1
#check Pack104.SixSet308.tested1
#print axioms Pack104.SixSet308.tested1
#check Pack104.SixSet308.proved
#print axioms Pack104.SixSet308.proved
#check Pack104.SixSet308.verified
#print axioms Pack104.SixSet308.verified
#check Pack104.SixSet309.core0
#print axioms Pack104.SixSet309.core0
#check Pack104.SixSet309.tested0
#print axioms Pack104.SixSet309.tested0
#check Pack104.SixSet309.core1
#print axioms Pack104.SixSet309.core1
#check Pack104.SixSet309.tested1
#print axioms Pack104.SixSet309.tested1
#check Pack104.SixSet309.proved
#print axioms Pack104.SixSet309.proved
#check Pack104.SixSet309.verified
#print axioms Pack104.SixSet309.verified
#check Close105.PartSix06.verified
#print axioms Close105.PartSix06.verified
#check Pack104.SixSet310.core0
#print axioms Pack104.SixSet310.core0
#check Pack104.SixSet310.tested0
#print axioms Pack104.SixSet310.tested0
#check Pack104.SixSet310.core1
#print axioms Pack104.SixSet310.core1
#check Pack104.SixSet310.tested1
#print axioms Pack104.SixSet310.tested1
#check Pack104.SixSet310.proved
#print axioms Pack104.SixSet310.proved
#check Pack104.SixSet310.verified
#print axioms Pack104.SixSet310.verified
#check Pack104.SixSet311.core0
#print axioms Pack104.SixSet311.core0
#check Pack104.SixSet311.tested0
#print axioms Pack104.SixSet311.tested0
#check Pack104.SixSet311.core1
#print axioms Pack104.SixSet311.core1
#check Pack104.SixSet311.tested1
#print axioms Pack104.SixSet311.tested1
#check Pack104.SixSet311.proved
#print axioms Pack104.SixSet311.proved
#check Pack104.SixSet311.verified
#print axioms Pack104.SixSet311.verified
#check Pack104.SixSet312.core0
#print axioms Pack104.SixSet312.core0
#check Pack104.SixSet312.tested0
#print axioms Pack104.SixSet312.tested0
#check Pack104.SixSet312.proved
#print axioms Pack104.SixSet312.proved
#check Pack104.SixSet312.verified
#print axioms Pack104.SixSet312.verified
#check Pack104.SixSet400.core0
#print axioms Pack104.SixSet400.core0
#check Pack104.SixSet400.tested0
#print axioms Pack104.SixSet400.tested0
#check Pack104.SixSet400.core1
#print axioms Pack104.SixSet400.core1
#check Pack104.SixSet400.tested1
#print axioms Pack104.SixSet400.tested1
#check Pack104.SixSet400.proved
#print axioms Pack104.SixSet400.proved
#check Pack104.SixSet400.verified
#print axioms Pack104.SixSet400.verified
#check Pack104.SixSet401.core0
#print axioms Pack104.SixSet401.core0
#check Pack104.SixSet401.tested0
#print axioms Pack104.SixSet401.tested0
#check Pack104.SixSet401.proved
#print axioms Pack104.SixSet401.proved
#check Pack104.SixSet401.verified
#print axioms Pack104.SixSet401.verified
#check Pack104.SixSet500.core0
#print axioms Pack104.SixSet500.core0
#check Pack104.SixSet500.tested0
#print axioms Pack104.SixSet500.tested0
#check Pack104.SixSet500.core1
#print axioms Pack104.SixSet500.core1
#check Pack104.SixSet500.tested1
#print axioms Pack104.SixSet500.tested1
#check Pack104.SixSet500.proved
#print axioms Pack104.SixSet500.proved
#check Pack104.SixSet500.verified
#print axioms Pack104.SixSet500.verified
#check Pack104.SixSet501.core0
#print axioms Pack104.SixSet501.core0
#check Pack104.SixSet501.tested0
#print axioms Pack104.SixSet501.tested0
#check Pack104.SixSet501.core1
#print axioms Pack104.SixSet501.core1
#check Pack104.SixSet501.tested1
#print axioms Pack104.SixSet501.tested1
#check Pack104.SixSet501.proved
#print axioms Pack104.SixSet501.proved
#check Pack104.SixSet501.verified
#print axioms Pack104.SixSet501.verified
#check Pack104.SixSet502.core0
#print axioms Pack104.SixSet502.core0
#check Pack104.SixSet502.tested0
#print axioms Pack104.SixSet502.tested0
#check Pack104.SixSet502.core1
#print axioms Pack104.SixSet502.core1
#check Pack104.SixSet502.tested1
#print axioms Pack104.SixSet502.tested1
#check Pack104.SixSet502.proved
#print axioms Pack104.SixSet502.proved
#check Pack104.SixSet502.verified
#print axioms Pack104.SixSet502.verified
#check Pack104.SixSet503.core0
#print axioms Pack104.SixSet503.core0
#check Pack104.SixSet503.tested0
#print axioms Pack104.SixSet503.tested0
#check Pack104.SixSet503.core1
#print axioms Pack104.SixSet503.core1
#check Pack104.SixSet503.tested1
#print axioms Pack104.SixSet503.tested1
#check Pack104.SixSet503.proved
#print axioms Pack104.SixSet503.proved
#check Pack104.SixSet503.verified
#print axioms Pack104.SixSet503.verified
#check Pack104.SixSet504.core0
#print axioms Pack104.SixSet504.core0
#check Pack104.SixSet504.tested0
#print axioms Pack104.SixSet504.tested0
#check Pack104.SixSet504.core1
#print axioms Pack104.SixSet504.core1
#check Pack104.SixSet504.tested1
#print axioms Pack104.SixSet504.tested1
#check Pack104.SixSet504.proved
#print axioms Pack104.SixSet504.proved
#check Pack104.SixSet504.verified
#print axioms Pack104.SixSet504.verified
#check Close105.PartSix07.verified
#print axioms Close105.PartSix07.verified
#check Pack104.SixSet505.core0
#print axioms Pack104.SixSet505.core0
#check Pack104.SixSet505.tested0
#print axioms Pack104.SixSet505.tested0
#check Pack104.SixSet505.core1
#print axioms Pack104.SixSet505.core1
#check Pack104.SixSet505.tested1
#print axioms Pack104.SixSet505.tested1
#check Pack104.SixSet505.proved
#print axioms Pack104.SixSet505.proved
#check Pack104.SixSet505.verified
#print axioms Pack104.SixSet505.verified
#check Pack104.SixSet506.core0
#print axioms Pack104.SixSet506.core0
#check Pack104.SixSet506.tested0
#print axioms Pack104.SixSet506.tested0
#check Pack104.SixSet506.core1
#print axioms Pack104.SixSet506.core1
#check Pack104.SixSet506.tested1
#print axioms Pack104.SixSet506.tested1
#check Pack104.SixSet506.proved
#print axioms Pack104.SixSet506.proved
#check Pack104.SixSet506.verified
#print axioms Pack104.SixSet506.verified
#check Pack104.SixSet507.core0
#print axioms Pack104.SixSet507.core0
#check Pack104.SixSet507.tested0
#print axioms Pack104.SixSet507.tested0
#check Pack104.SixSet507.proved
#print axioms Pack104.SixSet507.proved
#check Pack104.SixSet507.verified
#print axioms Pack104.SixSet507.verified
#check Close105.PartSix08.verified
#print axioms Close105.PartSix08.verified
#check Close105.SixRows.verified
#print axioms Close105.SixRows.verified
#check Close105.LateEight.verified
#print axioms Close105.LateEight.verified
#check Close105.EightRows.verified
#print axioms Close105.EightRows.verified
#check Close105.BatchRows.verified
#print axioms Close105.BatchRows.verified
#check Close105.agreesTrim
#print axioms Close105.agreesTrim
#check Close105.sameKeys
#print axioms Close105.sameKeys
#check Close105.compactOk
#print axioms Close105.compactOk
#check Close105.compactCertified
#print axioms Close105.compactCertified
#check Close105.compactLookup
#print axioms Close105.compactLookup
#check Close105.LatestRows.verified
#print axioms Close105.LatestRows.verified
#check Close105.LatestRows.size
#print axioms Close105.LatestRows.size
#check Close105.LatestRows.distinct
#print axioms Close105.LatestRows.distinct
#check Close105.OpenEight.exact0
#print axioms Close105.OpenEight.exact0
#check Close105.OpenEight.exact1
#print axioms Close105.OpenEight.exact1
#check Close105.OpenEight.exact2
#print axioms Close105.OpenEight.exact2
#check Close105.OpenEight.exact3
#print axioms Close105.OpenEight.exact3
#check Close105.OpenEight.exact4
#print axioms Close105.OpenEight.exact4
#check Close105.OpenEight.exact5
#print axioms Close105.OpenEight.exact5
#check Close105.OpenEight.exact6
#print axioms Close105.OpenEight.exact6
#check Close105.OpenEight.exact7
#print axioms Close105.OpenEight.exact7
#check Close105.OpenEight.exact8
#print axioms Close105.OpenEight.exact8
#check Close105.OpenEight.exact9
#print axioms Close105.OpenEight.exact9
#check Close105.OpenEight.exact10
#print axioms Close105.OpenEight.exact10
#check Close105.OpenEight.exact11
#print axioms Close105.OpenEight.exact11
#check Close105.OpenEight.exact12
#print axioms Close105.OpenEight.exact12
#check Close105.OpenEight.exact13
#print axioms Close105.OpenEight.exact13
#check Close105.OpenEight.exact14
#print axioms Close105.OpenEight.exact14
#check Close105.OpenEight.exact15
#print axioms Close105.OpenEight.exact15
#check Close105.OpenEight.exact16
#print axioms Close105.OpenEight.exact16
#check Close105.OpenEight.exact17
#print axioms Close105.OpenEight.exact17
#check Close105.OpenEight.exact18
#print axioms Close105.OpenEight.exact18
#check Close105.OpenEight.exact19
#print axioms Close105.OpenEight.exact19
#check Close105.OpenEight.exact20
#print axioms Close105.OpenEight.exact20
#check Close105.OpenEight.verified
#print axioms Close105.OpenEight.verified
#check Close105.Remaining8.exact0
#print axioms Close105.Remaining8.exact0
#check Close105.Remaining8.exact1
#print axioms Close105.Remaining8.exact1
#check Close105.Remaining8.exact2
#print axioms Close105.Remaining8.exact2
#check Close105.Remaining8.exact3
#print axioms Close105.Remaining8.exact3
#check Close105.Remaining8.exact4
#print axioms Close105.Remaining8.exact4
#check Close105.Remaining8.exact5
#print axioms Close105.Remaining8.exact5
#check Close105.Remaining8.exact6
#print axioms Close105.Remaining8.exact6
#check Close105.Remaining8.exact7
#print axioms Close105.Remaining8.exact7
#check Close105.Remaining8.exact8
#print axioms Close105.Remaining8.exact8
#check Close105.Remaining8.exact9
#print axioms Close105.Remaining8.exact9
#check Close105.Remaining8.exact10
#print axioms Close105.Remaining8.exact10
#check Close105.Remaining8.exact11
#print axioms Close105.Remaining8.exact11
#check Close105.Remaining8.exact12
#print axioms Close105.Remaining8.exact12
#check Close105.Remaining8.exact13
#print axioms Close105.Remaining8.exact13
#check Close105.Remaining8.exact14
#print axioms Close105.Remaining8.exact14
#check Close105.Remaining8.exact15
#print axioms Close105.Remaining8.exact15
#check Close105.Remaining8.exact16
#print axioms Close105.Remaining8.exact16
#check Close105.Remaining8.exact17
#print axioms Close105.Remaining8.exact17
#check Close105.Remaining8.exact18
#print axioms Close105.Remaining8.exact18
#check Close105.Remaining8.exact19
#print axioms Close105.Remaining8.exact19
#check Close105.Remaining8.verified
#print axioms Close105.Remaining8.verified
#check Close105.lastKeys
#print axioms Close105.lastKeys
#check Close105.certified7
#print axioms Close105.certified7
#check Close105.safe7
#print axioms Close105.safe7
#check Close105.covers7
#print axioms Close105.covers7
#check Close105.total7
#print axioms Close105.total7
#check Close105.noSolution7
#print axioms Close105.noSolution7
#check Close105.replay7
#print axioms Close105.replay7
#check Close105.seven
#print axioms Close105.seven
#check Close105.afterFive
#print axioms Close105.afterFive
#check Close105.afterSix
#print axioms Close105.afterSix
#check Close105.newEight
#print axioms Close105.newEight
#check Close105.accounting8
#print axioms Close105.accounting8
#check Close105.accounting
#print axioms Close105.accounting
#check Close105.split8
#print axioms Close105.split8
#check Close105.asked
#print axioms Close105.asked
#check Close105.partition
#print axioms Close105.partition
#check Close105.archive
#print axioms Close105.archive
#check Close105.domain
#print axioms Close105.domain
#check Close105.distinct
#print axioms Close105.distinct
#check Close105.absent
#print axioms Close105.absent
#check Close105.exactGap
#print axioms Close105.exactGap
#check Close105.available
#print axioms Close105.available
#check Close105.ready8
#print axioms Close105.ready8
#check Close105.installed8
#print axioms Close105.installed8
#check Close105.exactRequired
#print axioms Close105.exactRequired
#check Close105.exactBank
#print axioms Close105.exactBank
#check Close105.eight
#print axioms Close105.eight
#check Close105.minimum
#print axioms Close105.minimum
#check Close105.original
#print axioms Close105.original
#check Close105.pointwise
#print axioms Close105.pointwise
#check Close105.sameTable
#print axioms Close105.sameTable
