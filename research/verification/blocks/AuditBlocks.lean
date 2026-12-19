import ResidualTask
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
    if #[`DigitBound,`ColumnWord,`CachedRows,`PackedHorner,`Subsystem,`Substitute,`Pattern3x000,`WorkedTriple,`FillRows,`Archive,`KeySet,`Case00011,`Case00012,`Case00013,`Case00014,`Case00120,`Case01588,`Case01589,`Case04193,`Case04915,`Case05004,`Case05029,`Case05229,`Case05475,`Case05550,`Case05751,`Case08775,`Case08865,`Case09136,`Case09410,`Case09417,`Case09418,`Case09708,`StrictEntries,`UnaryEntries,`Squares,`SquareSet00,`LedgerA00,`SquareSet01,`LedgerA01,`SquareSet02,`LedgerA02,`SquareSet03,`SquareSet04,`SquareSet05,`SquareSet06,`LedgerA03,`LedgerA04,`Pattern3x001,`Pattern3x002,`Pattern4x000,`LedgerA05,`Pattern4x001,`Pattern4x002,`LedgerA06,`Pattern4x003,`Pattern4x004,`LedgerA07,`Pattern4x005,`Pattern4x006,`LedgerA08,`Pattern4x007,`Pattern4x008,`LedgerA09,`Pattern4x009,`Pattern4x010,`LedgerA10,`Pattern4x011,`Pattern4x012,`LedgerA11,`Pattern4x013,`Pattern4x014,`Pattern4x015,`LedgerA12,`Pattern4x016,`Pattern4x017,`Pattern4x018,`Pattern4x019,`LedgerA13,`Pattern4x020,`Pattern4x021,`Pattern4x022,`Pattern4x023,`Pattern4x024,`Pattern4x025,`Pattern4x026,`Pattern4x027,`Pattern4x028,`Pattern4x029,`LedgerA14,`Pattern4x030,`Pattern4x031,`Pattern4x032,`Pattern4x033,`Pattern4x034,`Pattern4x035,`Pattern4x036,`Pattern4x037,`Pattern4x038,`Pattern4x039,`Pattern4x040,`Pattern4x041,`Pattern4x042,`Pattern4x043,`Pattern4x044,`Pattern4x045,`Pattern4x046,`Pattern4x047,`Pattern4x048,`Pattern4x049,`Pattern4x050,`Pattern4x051,`LedgerA15,`Pattern4x052,`Pattern4x053,`Pattern4x054,`LedgerA16,`SmallSystems,`Pattern5x875,`Pattern5x885,`Pattern5x884,`Pattern5x897,`Pattern5x872,`Pattern5x879,`Pattern5x876,`Pattern5x878,`Pattern5x846,`Pattern5x886,`Pattern5x631,`Pattern5x882,`Pattern5x891,`Pattern5x873,`Pattern5x887,`Pattern5x845,`Pattern5x896,`Pattern5x877,`Pattern5x892,`Pattern5x859,`Pattern5x802,`Pattern5x856,`LedgerB00,`Pattern5x569,`Pattern5x646,`Pattern5x575,`Pattern5x857,`Pattern5x858,`Pattern5x559,`Pattern5x871,`Pattern5x551,`Pattern5x552,`Pattern5x571,`Pattern5x642,`Pattern5x795,`Pattern5x801,`Pattern5x587,`Pattern5x527,`Pattern5x779,`Pattern5x798,`Pattern5x810,`Pattern5x576,`Pattern5x360,`Pattern5x865,`Pattern5x790,`LedgerB01,`Pattern5x869,`Pattern5x888,`Pattern5x342,`Pattern5x812,`Pattern5x553,`Pattern5x358,`Pattern5x539,`Pattern5x881,`Pattern5x395,`Pattern5x893,`Pattern5x367,`Pattern5x380,`Pattern5x545,`Pattern5x811,`Pattern5x451,`Pattern5x369,`Pattern5x889,`Pattern5x822,`Pattern5x347,`Pattern5x808,`Pattern5x537,`Pattern5x582,`LedgerB02,`Pattern5x577,`Pattern5x336,`Pattern5x820,`Pattern5x334,`Pattern5x528,`Pattern5x448,`Pattern5x437,`Pattern5x643,`Pattern5x578,`Pattern5x789,`Pattern5x572,`Pattern5x426,`Pattern5x332,`Pattern5x529,`Pattern5x791,`Pattern5x781,`Pattern5x601,`Pattern5x640,`Pattern5x409,`Pattern5x855,`Pattern5x431,`Pattern5x785,`LedgerB03,`Pattern5x401,`Pattern5x524,`Pattern5x819,`Pattern5x424,`Pattern5x446,`Pattern5x441,`Pattern5x548,`Pattern5x641,`Pattern5x411,`Pattern5x591,`Pattern5x364,`Pattern5x370,`Pattern5x792,`Pattern5x854,`Pattern5x433,`Pattern5x848,`Pattern5x579,`Pattern5x777,`Pattern5x567,`Pattern5x541,`Pattern5x349,`Pattern5x429,`LedgerB04,`Pattern5x536,`Pattern5x778,`Pattern5x449,`Pattern5x439,`Pattern5x566,`Pattern5x435,`Pattern5x605,`Pattern5x813,`Pattern5x868,`Pattern5x814,`Pattern5x796,`Pattern5x407,`Pattern5x637,`Pattern5x806,`Pattern5x647,`Pattern5x416,`Pattern5x405,`Pattern5x596,`Pattern5x589,`Pattern5x350,`Pattern5x530,`Pattern5x404,`LedgerB05,`Pattern5x780,`Pattern5x860,`Pattern5x434,`Pattern5x598,`Pattern5x428,`Pattern5x389,`Pattern5x354,`Pattern5x805,`Pattern5x883,`Pattern5x634,`Pattern5x590,`Pattern5x574,`Pattern5x639,`Pattern5x584,`Pattern5x344,`Pattern5x556,`Pattern5x420,`Pattern5x593,`Pattern5x773,`Pattern5x402,`Pattern5x368,`Pattern5x445,`LedgerB06,`Pattern5x382,`Pattern5x375,`Pattern5x864,`Pattern5x355,`Pattern5x538,`Pattern5x391,`Pattern5x383,`Pattern5x592,`Pattern5x638,`Pattern5x635,`Pattern5x339,`Pattern5x644,`Pattern5x809,`Pattern5x555,`Pattern5x345,`Pattern5x815,`Pattern5x851,`Pattern5x867,`Pattern5x452,`Pattern5x561,`Pattern5x547,`Pattern5x636,`LedgerB07,`Pattern5x776,`Pattern5x379,`Pattern5x565,`Pattern5x385,`Pattern5x568,`Pattern5x408,`Pattern5x357,`Pattern5x549,`Pattern5x583,`Pattern5x415,`Pattern5x794,`Pattern5x554,`Pattern5x531,`Pattern5x353,`Pattern5x546,`Pattern5x365,`Pattern5x816,`Pattern5x521,`Pattern5x341,`Pattern5x377,`Pattern5x606,`Pattern5x786,`LedgerB08,`Pattern5x580,`Pattern5x522,`Pattern5x436,`Pattern5x849,`Pattern5x853,`Pattern5x585,`Pattern5x870,`Pattern5x526,`Pattern5x558,`Pattern5x362,`Pattern5x535,`Pattern5x392,`Pattern5x562,`Pattern5x444,`Pattern5x774,`Pattern5x338,`Pattern5x430,`Pattern5x372,`Pattern5x610,`Pattern5x386,`Pattern5x563,`Pattern5x443,`LedgerB09,`Pattern5x340,`Pattern5x440,`Pattern5x880,`Pattern5x418,`Pattern5x597,`Pattern5x356,`Pattern5x570,`Pattern5x442,`Pattern5x821,`Pattern5x784,`Pattern5x890,`Pattern5x343,`Pattern5x374,`Pattern5x373,`Pattern5x852,`Pattern5x412,`Pattern5x363,`Pattern5x632,`Pattern5x371,`Pattern5x399,`Pattern5x604,`Pattern5x413,`LedgerB10,`Pattern5x611,`Pattern5x800,`Pattern5x534,`Pattern5x406,`Pattern5x612,`Pattern5x581,`Pattern5x803,`Pattern5x797,`Pattern5x523,`Pattern5x603,`Pattern5x599,`Pattern5x387,`Pattern5x335,`Pattern5x557,`Pattern5x894,`Pattern5x400,`Pattern5x817,`Pattern5x633,`Pattern5x850,`Pattern5x595,`Pattern5x422,`Pattern5x417,`LedgerB11,`Pattern5x608,`Pattern5x398,`Pattern5x333,`Pattern5x607,`Pattern5x863,`Pattern5x818,`Pattern5x550,`Pattern5x560,`Pattern5x384,`Pattern5x861,`Pattern5x594,`Pattern5x346,`Pattern5x427,`Pattern5x542,`Pattern5x586,`Pattern5x648,`Pattern5x862,`Pattern5x419,`Pattern5x630,`Pattern5x588,`Pattern5x782,`Pattern5x394,`LedgerB12,`Pattern5x393,`Pattern5x540,`Pattern5x421,`Pattern5x775,`Pattern5x866,`Pattern5x396,`Pattern5x532,`Pattern5x397,`Pattern5x337,`Pattern5x376,`Pattern5x804,`Pattern5x823,`Pattern5x378,`Pattern5x381,`Pattern5x609,`Pattern5x366,`Pattern5x359,`Pattern5x787,`Pattern5x543,`Pattern5x645,`Pattern5x432,`Pattern5x520,`LedgerB13,`Pattern5x895,`Pattern5x799,`Pattern5x438,`Pattern5x600,`Pattern5x807,`Pattern5x564,`Pattern5x450,`Pattern5x602,`Pattern5x793,`Pattern5x425,`Pattern5x447,`Pattern5x352,`Pattern5x544,`Pattern5x533,`Pattern5x525,`Pattern5x351,`Pattern5x874,`Pattern5x847,`Pattern5x361,`Pattern5x423,`Pattern5x788,`Pattern5x403,`LedgerB14,`Pattern5x783,`Pattern5x573,`Pattern5x390,`Pattern5x348,`Pattern5x414,`Pattern5x388,`Pattern5x410,`LedgerB15,`FiveSeven,`Pattern5x085,`Pattern5x062,`Pattern5x735,`Pattern5x056,`Pattern5x075,`Pattern5x206,`Pattern5x070,`Pattern5x165,`Pattern5x166,`Pattern5x142,`Pattern5x742,`Pattern5x495,`Pattern5x037,`Pattern5x017,`Pattern5x229,`Pattern5x042,`Pattern5x038,`Pattern5x243,`Pattern5x049,`Pattern5x322,`Pattern5x152,`Pattern5x104,`LedgerC00,`Pattern5x088,`Pattern5x120,`Pattern5x151,`Pattern5x191,`Pattern5x326,`Pattern5x116,`Pattern5x295,`Pattern5x097,`Pattern5x746,`Pattern5x216,`Pattern5x138,`Pattern5x177,`Pattern5x014,`Pattern5x000,`Pattern5x052,`Pattern5x040,`Pattern5x051,`Pattern5x274,`Pattern5x469,`Pattern5x197,`Pattern5x128,`Pattern5x023,`LedgerC01,`Pattern5x078,`Pattern5x487,`Pattern5x154,`Pattern5x048,`Pattern5x331,`Pattern5x148,`Pattern5x679,`Pattern5x199,`Pattern5x161,`Pattern5x107,`Pattern5x269,`Pattern5x275,`Pattern5x225,`Pattern5x071,`Pattern5x315,`Pattern5x483,`Pattern5x499,`Pattern5x297,`Pattern5x303,`Pattern5x092,`Pattern5x237,`Pattern5x321,`LedgerC02,`Pattern5x170,`Pattern5x309,`Pattern5x009,`Pattern5x035,`Pattern5x022,`Pattern5x494,`Pattern5x235,`Pattern5x268,`Pattern5x238,`Pattern5x089,`Pattern5x100,`Pattern5x036,`Pattern5x106,`Pattern5x504,`Pattern5x480,`Pattern5x059,`Pattern5x044,`Pattern5x156,`Pattern5x130,`Pattern5x207,`Pattern5x227,`Pattern5x187,`LedgerC03,`Pattern5x080,`Pattern5x325,`Pattern5x242,`Pattern5x293,`Pattern5x486,`Pattern5x101,`Pattern5x084,`Pattern5x033,`Pattern5x313,`Pattern5x245,`Pattern5x300,`Pattern5x329,`Pattern5x684,`Pattern5x175,`Pattern5x068,`Pattern5x041,`Pattern5x463,`Pattern5x122,`Pattern5x289,`Pattern5x112,`Pattern5x114,`Pattern5x025,`LedgerC04,`Pattern5x063,`Pattern5x183,`Pattern5x252,`Pattern5x099,`Pattern5x205,`Pattern5x050,`Pattern5x047,`Pattern5x143,`Pattern5x195,`Pattern5x026,`Pattern5x153,`Pattern5x103,`Pattern5x167,`Pattern5x030,`Pattern5x144,`Pattern5x039,`Pattern5x500,`Pattern5x505,`Pattern5x096,`Pattern5x674,`Pattern5x011,`Pattern5x240,`LedgerC05,`Pattern5x188,`Pattern5x113,`Pattern5x155,`Pattern5x010,`Pattern5x021,`Pattern5x200,`Pattern5x178,`Pattern5x267,`Pattern5x307,`Pattern5x082,`Pattern5x475,`Pattern5x149,`Pattern5x001,`Pattern5x474,`Pattern5x201,`Pattern5x168,`Pattern5x163,`Pattern5x110,`Pattern5x176,`Pattern5x124,`Pattern5x147,`Pattern5x007,`LedgerC06,`Pattern5x173,`Pattern5x087,`Pattern5x272,`Pattern5x291,`Pattern5x306,`Pattern5x108,`Pattern5x133,`Pattern5x253,`Pattern5x255,`Pattern5x209,`Pattern5x294,`Pattern5x519,`Pattern5x221,`Pattern5x492,`Pattern5x189,`Pattern5x260,`Pattern5x127,`Pattern5x517,`Pattern5x473,`Pattern5x069,`Pattern5x467,`Pattern5x002,`LedgerC07,`Pattern5x282,`Pattern5x072,`Pattern5x479,`Pattern5x254,`Pattern5x171,`Pattern5x019,`Pattern5x117,`Pattern5x005,`Pattern5x174,`Pattern5x182,`Pattern5x135,`Pattern5x150,`Pattern5x046,`Pattern5x076,`Pattern5x086,`Pattern5x476,`Pattern5x180,`Pattern5x290,`Pattern5x027,`Pattern5x222,`Pattern5x102,`Pattern5x721,`LedgerC08,`Pattern5x518,`Pattern5x134,`Pattern5x137,`Pattern5x208,`Pattern5x506,`Pattern5x460,`Pattern5x186,`Pattern5x020,`Pattern5x145,`Pattern5x179,`Pattern5x140,`Pattern5x286,`Pattern5x318,`Pattern5x119,`Pattern5x016,`Pattern5x172,`Pattern5x121,`Pattern5x125,`Pattern5x512,`Pattern5x029,`Pattern5x095,`Pattern5x060,`LedgerC09,`Pattern5x213,`Pattern5x157,`Pattern5x159,`Pattern5x024,`Pattern5x283,`Pattern5x115,`Pattern5x057,`Pattern5x308,`Pattern5x105,`Pattern5x292,`Pattern5x219,`Pattern5x141,`Pattern5x053,`Pattern5x034,`Pattern5x210,`Pattern5x244,`Pattern5x489,`Pattern5x132,`Pattern5x067,`Pattern5x468,`Pattern5x323,`Pattern5x265,`LedgerC10,`Pattern5x093,`Pattern5x065,`Pattern5x061,`Pattern5x181,`Pattern5x006,`Pattern5x136,`Pattern5x169,`Pattern5x083,`Pattern5x270,`Pattern5x249,`Pattern5x763,`Pattern5x324,`Pattern5x314,`Pattern5x004,`Pattern5x129,`Pattern5x074,`Pattern5x073,`Pattern5x094,`Pattern5x160,`Pattern5x109,`Pattern5x228,`Pattern5x212,`LedgerC11,`Pattern5x311,`Pattern5x224,`Pattern5x098,`Pattern5x218,`Pattern5x287,`Pattern5x768,`Pattern5x064,`Pattern5x477,`Pattern5x198,`Pattern5x077,`Pattern5x012,`Pattern5x031,`Pattern5x015,`Pattern5x211,`Pattern5x496,`Pattern5x139,`Pattern5x675,`Pattern5x045,`Pattern5x185,`Pattern5x090,`Pattern5x081,`Pattern5x736,`LedgerC12,`Pattern5x717,`Pattern5x266,`Pattern5x018,`Pattern5x259,`Pattern5x162,`Pattern5x223,`Pattern5x220,`Pattern5x184,`Pattern5x028,`Pattern5x158,`Pattern5x651,`Pattern5x327,`Pattern5x271,`Pattern5x032,`Pattern5x164,`Pattern5x066,`Pattern5x258,`Pattern5x146,`Pattern5x503,`Pattern5x008,`Pattern5x281,`Pattern5x003,`LedgerC13,`Pattern5x277,`Pattern5x111,`Pattern5x493,`Pattern5x239,`Pattern5x013,`Pattern5x485,`Pattern5x285,`Pattern5x490,`Pattern5x241,`Pattern5x055,`Pattern5x759,`Pattern5x123,`Pattern5x471,`Pattern5x328,`Pattern5x091,`Pattern5x246,`Pattern5x054,`Pattern5x261,`Pattern5x131,`Pattern5x215,`Pattern5x263,`Pattern5x118,`LedgerC14,`Pattern5x716,`Pattern5x043,`Pattern5x251,`Pattern5x310,`Pattern5x478,`Pattern5x058,`Pattern5x079,`LedgerC15,`FiveEight,`FullRecords,`Known7,`Known8,`ExtraRecords,`TraceSafety,`SavedTables,`BlockSafety,`LookupSafe,`Residue7,`SevenBook,`Residue8,`ExactKeys,`SignedInput00,`SignedInput01,`SignedInput02,`SignedInput03,`SignedInput04,`SignedInput05,`SignedInput06,`SignedInput07,`SignedInput08,`SignedInput09,`SignedInput10,`SignedInput11,`SignedInput12,`SignedInput13,`SignedInput14,`SignedInput15,`SignedInput16,`SignedInput17,`SignedInput18,`SignedInput19,`SignedInput20,`SignedInput21,`SignedInput22,`SignedInput23,`SignedInput24,`SignedInput25,`SignedInput26,`SignedInput27,`SignedInput28,`SignedInput29,`SignedTables,`ResidualTask].contains name then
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
  unless modules == 870 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => #[`DigitBound,`ColumnWord,`CachedRows,`PackedHorner,`Subsystem,`Substitute,`Pattern3x000,`WorkedTriple,`FillRows,`Archive,`KeySet,`Case00011,`Case00012,`Case00013,`Case00014,`Case00120,`Case01588,`Case01589,`Case04193,`Case04915,`Case05004,`Case05029,`Case05229,`Case05475,`Case05550,`Case05751,`Case08775,`Case08865,`Case09136,`Case09410,`Case09417,`Case09418,`Case09708,`StrictEntries,`UnaryEntries,`Squares,`SquareSet00,`LedgerA00,`SquareSet01,`LedgerA01,`SquareSet02,`LedgerA02,`SquareSet03,`SquareSet04,`SquareSet05,`SquareSet06,`LedgerA03,`LedgerA04,`Pattern3x001,`Pattern3x002,`Pattern4x000,`LedgerA05,`Pattern4x001,`Pattern4x002,`LedgerA06,`Pattern4x003,`Pattern4x004,`LedgerA07,`Pattern4x005,`Pattern4x006,`LedgerA08,`Pattern4x007,`Pattern4x008,`LedgerA09,`Pattern4x009,`Pattern4x010,`LedgerA10,`Pattern4x011,`Pattern4x012,`LedgerA11,`Pattern4x013,`Pattern4x014,`Pattern4x015,`LedgerA12,`Pattern4x016,`Pattern4x017,`Pattern4x018,`Pattern4x019,`LedgerA13,`Pattern4x020,`Pattern4x021,`Pattern4x022,`Pattern4x023,`Pattern4x024,`Pattern4x025,`Pattern4x026,`Pattern4x027,`Pattern4x028,`Pattern4x029,`LedgerA14,`Pattern4x030,`Pattern4x031,`Pattern4x032,`Pattern4x033,`Pattern4x034,`Pattern4x035,`Pattern4x036,`Pattern4x037,`Pattern4x038,`Pattern4x039,`Pattern4x040,`Pattern4x041,`Pattern4x042,`Pattern4x043,`Pattern4x044,`Pattern4x045,`Pattern4x046,`Pattern4x047,`Pattern4x048,`Pattern4x049,`Pattern4x050,`Pattern4x051,`LedgerA15,`Pattern4x052,`Pattern4x053,`Pattern4x054,`LedgerA16,`SmallSystems,`Pattern5x875,`Pattern5x885,`Pattern5x884,`Pattern5x897,`Pattern5x872,`Pattern5x879,`Pattern5x876,`Pattern5x878,`Pattern5x846,`Pattern5x886,`Pattern5x631,`Pattern5x882,`Pattern5x891,`Pattern5x873,`Pattern5x887,`Pattern5x845,`Pattern5x896,`Pattern5x877,`Pattern5x892,`Pattern5x859,`Pattern5x802,`Pattern5x856,`LedgerB00,`Pattern5x569,`Pattern5x646,`Pattern5x575,`Pattern5x857,`Pattern5x858,`Pattern5x559,`Pattern5x871,`Pattern5x551,`Pattern5x552,`Pattern5x571,`Pattern5x642,`Pattern5x795,`Pattern5x801,`Pattern5x587,`Pattern5x527,`Pattern5x779,`Pattern5x798,`Pattern5x810,`Pattern5x576,`Pattern5x360,`Pattern5x865,`Pattern5x790,`LedgerB01,`Pattern5x869,`Pattern5x888,`Pattern5x342,`Pattern5x812,`Pattern5x553,`Pattern5x358,`Pattern5x539,`Pattern5x881,`Pattern5x395,`Pattern5x893,`Pattern5x367,`Pattern5x380,`Pattern5x545,`Pattern5x811,`Pattern5x451,`Pattern5x369,`Pattern5x889,`Pattern5x822,`Pattern5x347,`Pattern5x808,`Pattern5x537,`Pattern5x582,`LedgerB02,`Pattern5x577,`Pattern5x336,`Pattern5x820,`Pattern5x334,`Pattern5x528,`Pattern5x448,`Pattern5x437,`Pattern5x643,`Pattern5x578,`Pattern5x789,`Pattern5x572,`Pattern5x426,`Pattern5x332,`Pattern5x529,`Pattern5x791,`Pattern5x781,`Pattern5x601,`Pattern5x640,`Pattern5x409,`Pattern5x855,`Pattern5x431,`Pattern5x785,`LedgerB03,`Pattern5x401,`Pattern5x524,`Pattern5x819,`Pattern5x424,`Pattern5x446,`Pattern5x441,`Pattern5x548,`Pattern5x641,`Pattern5x411,`Pattern5x591,`Pattern5x364,`Pattern5x370,`Pattern5x792,`Pattern5x854,`Pattern5x433,`Pattern5x848,`Pattern5x579,`Pattern5x777,`Pattern5x567,`Pattern5x541,`Pattern5x349,`Pattern5x429,`LedgerB04,`Pattern5x536,`Pattern5x778,`Pattern5x449,`Pattern5x439,`Pattern5x566,`Pattern5x435,`Pattern5x605,`Pattern5x813,`Pattern5x868,`Pattern5x814,`Pattern5x796,`Pattern5x407,`Pattern5x637,`Pattern5x806,`Pattern5x647,`Pattern5x416,`Pattern5x405,`Pattern5x596,`Pattern5x589,`Pattern5x350,`Pattern5x530,`Pattern5x404,`LedgerB05,`Pattern5x780,`Pattern5x860,`Pattern5x434,`Pattern5x598,`Pattern5x428,`Pattern5x389,`Pattern5x354,`Pattern5x805,`Pattern5x883,`Pattern5x634,`Pattern5x590,`Pattern5x574,`Pattern5x639,`Pattern5x584,`Pattern5x344,`Pattern5x556,`Pattern5x420,`Pattern5x593,`Pattern5x773,`Pattern5x402,`Pattern5x368,`Pattern5x445,`LedgerB06,`Pattern5x382,`Pattern5x375,`Pattern5x864,`Pattern5x355,`Pattern5x538,`Pattern5x391,`Pattern5x383,`Pattern5x592,`Pattern5x638,`Pattern5x635,`Pattern5x339,`Pattern5x644,`Pattern5x809,`Pattern5x555,`Pattern5x345,`Pattern5x815,`Pattern5x851,`Pattern5x867,`Pattern5x452,`Pattern5x561,`Pattern5x547,`Pattern5x636,`LedgerB07,`Pattern5x776,`Pattern5x379,`Pattern5x565,`Pattern5x385,`Pattern5x568,`Pattern5x408,`Pattern5x357,`Pattern5x549,`Pattern5x583,`Pattern5x415,`Pattern5x794,`Pattern5x554,`Pattern5x531,`Pattern5x353,`Pattern5x546,`Pattern5x365,`Pattern5x816,`Pattern5x521,`Pattern5x341,`Pattern5x377,`Pattern5x606,`Pattern5x786,`LedgerB08,`Pattern5x580,`Pattern5x522,`Pattern5x436,`Pattern5x849,`Pattern5x853,`Pattern5x585,`Pattern5x870,`Pattern5x526,`Pattern5x558,`Pattern5x362,`Pattern5x535,`Pattern5x392,`Pattern5x562,`Pattern5x444,`Pattern5x774,`Pattern5x338,`Pattern5x430,`Pattern5x372,`Pattern5x610,`Pattern5x386,`Pattern5x563,`Pattern5x443,`LedgerB09,`Pattern5x340,`Pattern5x440,`Pattern5x880,`Pattern5x418,`Pattern5x597,`Pattern5x356,`Pattern5x570,`Pattern5x442,`Pattern5x821,`Pattern5x784,`Pattern5x890,`Pattern5x343,`Pattern5x374,`Pattern5x373,`Pattern5x852,`Pattern5x412,`Pattern5x363,`Pattern5x632,`Pattern5x371,`Pattern5x399,`Pattern5x604,`Pattern5x413,`LedgerB10,`Pattern5x611,`Pattern5x800,`Pattern5x534,`Pattern5x406,`Pattern5x612,`Pattern5x581,`Pattern5x803,`Pattern5x797,`Pattern5x523,`Pattern5x603,`Pattern5x599,`Pattern5x387,`Pattern5x335,`Pattern5x557,`Pattern5x894,`Pattern5x400,`Pattern5x817,`Pattern5x633,`Pattern5x850,`Pattern5x595,`Pattern5x422,`Pattern5x417,`LedgerB11,`Pattern5x608,`Pattern5x398,`Pattern5x333,`Pattern5x607,`Pattern5x863,`Pattern5x818,`Pattern5x550,`Pattern5x560,`Pattern5x384,`Pattern5x861,`Pattern5x594,`Pattern5x346,`Pattern5x427,`Pattern5x542,`Pattern5x586,`Pattern5x648,`Pattern5x862,`Pattern5x419,`Pattern5x630,`Pattern5x588,`Pattern5x782,`Pattern5x394,`LedgerB12,`Pattern5x393,`Pattern5x540,`Pattern5x421,`Pattern5x775,`Pattern5x866,`Pattern5x396,`Pattern5x532,`Pattern5x397,`Pattern5x337,`Pattern5x376,`Pattern5x804,`Pattern5x823,`Pattern5x378,`Pattern5x381,`Pattern5x609,`Pattern5x366,`Pattern5x359,`Pattern5x787,`Pattern5x543,`Pattern5x645,`Pattern5x432,`Pattern5x520,`LedgerB13,`Pattern5x895,`Pattern5x799,`Pattern5x438,`Pattern5x600,`Pattern5x807,`Pattern5x564,`Pattern5x450,`Pattern5x602,`Pattern5x793,`Pattern5x425,`Pattern5x447,`Pattern5x352,`Pattern5x544,`Pattern5x533,`Pattern5x525,`Pattern5x351,`Pattern5x874,`Pattern5x847,`Pattern5x361,`Pattern5x423,`Pattern5x788,`Pattern5x403,`LedgerB14,`Pattern5x783,`Pattern5x573,`Pattern5x390,`Pattern5x348,`Pattern5x414,`Pattern5x388,`Pattern5x410,`LedgerB15,`FiveSeven,`Pattern5x085,`Pattern5x062,`Pattern5x735,`Pattern5x056,`Pattern5x075,`Pattern5x206,`Pattern5x070,`Pattern5x165,`Pattern5x166,`Pattern5x142,`Pattern5x742,`Pattern5x495,`Pattern5x037,`Pattern5x017,`Pattern5x229,`Pattern5x042,`Pattern5x038,`Pattern5x243,`Pattern5x049,`Pattern5x322,`Pattern5x152,`Pattern5x104,`LedgerC00,`Pattern5x088,`Pattern5x120,`Pattern5x151,`Pattern5x191,`Pattern5x326,`Pattern5x116,`Pattern5x295,`Pattern5x097,`Pattern5x746,`Pattern5x216,`Pattern5x138,`Pattern5x177,`Pattern5x014,`Pattern5x000,`Pattern5x052,`Pattern5x040,`Pattern5x051,`Pattern5x274,`Pattern5x469,`Pattern5x197,`Pattern5x128,`Pattern5x023,`LedgerC01,`Pattern5x078,`Pattern5x487,`Pattern5x154,`Pattern5x048,`Pattern5x331,`Pattern5x148,`Pattern5x679,`Pattern5x199,`Pattern5x161,`Pattern5x107,`Pattern5x269,`Pattern5x275,`Pattern5x225,`Pattern5x071,`Pattern5x315,`Pattern5x483,`Pattern5x499,`Pattern5x297,`Pattern5x303,`Pattern5x092,`Pattern5x237,`Pattern5x321,`LedgerC02,`Pattern5x170,`Pattern5x309,`Pattern5x009,`Pattern5x035,`Pattern5x022,`Pattern5x494,`Pattern5x235,`Pattern5x268,`Pattern5x238,`Pattern5x089,`Pattern5x100,`Pattern5x036,`Pattern5x106,`Pattern5x504,`Pattern5x480,`Pattern5x059,`Pattern5x044,`Pattern5x156,`Pattern5x130,`Pattern5x207,`Pattern5x227,`Pattern5x187,`LedgerC03,`Pattern5x080,`Pattern5x325,`Pattern5x242,`Pattern5x293,`Pattern5x486,`Pattern5x101,`Pattern5x084,`Pattern5x033,`Pattern5x313,`Pattern5x245,`Pattern5x300,`Pattern5x329,`Pattern5x684,`Pattern5x175,`Pattern5x068,`Pattern5x041,`Pattern5x463,`Pattern5x122,`Pattern5x289,`Pattern5x112,`Pattern5x114,`Pattern5x025,`LedgerC04,`Pattern5x063,`Pattern5x183,`Pattern5x252,`Pattern5x099,`Pattern5x205,`Pattern5x050,`Pattern5x047,`Pattern5x143,`Pattern5x195,`Pattern5x026,`Pattern5x153,`Pattern5x103,`Pattern5x167,`Pattern5x030,`Pattern5x144,`Pattern5x039,`Pattern5x500,`Pattern5x505,`Pattern5x096,`Pattern5x674,`Pattern5x011,`Pattern5x240,`LedgerC05,`Pattern5x188,`Pattern5x113,`Pattern5x155,`Pattern5x010,`Pattern5x021,`Pattern5x200,`Pattern5x178,`Pattern5x267,`Pattern5x307,`Pattern5x082,`Pattern5x475,`Pattern5x149,`Pattern5x001,`Pattern5x474,`Pattern5x201,`Pattern5x168,`Pattern5x163,`Pattern5x110,`Pattern5x176,`Pattern5x124,`Pattern5x147,`Pattern5x007,`LedgerC06,`Pattern5x173,`Pattern5x087,`Pattern5x272,`Pattern5x291,`Pattern5x306,`Pattern5x108,`Pattern5x133,`Pattern5x253,`Pattern5x255,`Pattern5x209,`Pattern5x294,`Pattern5x519,`Pattern5x221,`Pattern5x492,`Pattern5x189,`Pattern5x260,`Pattern5x127,`Pattern5x517,`Pattern5x473,`Pattern5x069,`Pattern5x467,`Pattern5x002,`LedgerC07,`Pattern5x282,`Pattern5x072,`Pattern5x479,`Pattern5x254,`Pattern5x171,`Pattern5x019,`Pattern5x117,`Pattern5x005,`Pattern5x174,`Pattern5x182,`Pattern5x135,`Pattern5x150,`Pattern5x046,`Pattern5x076,`Pattern5x086,`Pattern5x476,`Pattern5x180,`Pattern5x290,`Pattern5x027,`Pattern5x222,`Pattern5x102,`Pattern5x721,`LedgerC08,`Pattern5x518,`Pattern5x134,`Pattern5x137,`Pattern5x208,`Pattern5x506,`Pattern5x460,`Pattern5x186,`Pattern5x020,`Pattern5x145,`Pattern5x179,`Pattern5x140,`Pattern5x286,`Pattern5x318,`Pattern5x119,`Pattern5x016,`Pattern5x172,`Pattern5x121,`Pattern5x125,`Pattern5x512,`Pattern5x029,`Pattern5x095,`Pattern5x060,`LedgerC09,`Pattern5x213,`Pattern5x157,`Pattern5x159,`Pattern5x024,`Pattern5x283,`Pattern5x115,`Pattern5x057,`Pattern5x308,`Pattern5x105,`Pattern5x292,`Pattern5x219,`Pattern5x141,`Pattern5x053,`Pattern5x034,`Pattern5x210,`Pattern5x244,`Pattern5x489,`Pattern5x132,`Pattern5x067,`Pattern5x468,`Pattern5x323,`Pattern5x265,`LedgerC10,`Pattern5x093,`Pattern5x065,`Pattern5x061,`Pattern5x181,`Pattern5x006,`Pattern5x136,`Pattern5x169,`Pattern5x083,`Pattern5x270,`Pattern5x249,`Pattern5x763,`Pattern5x324,`Pattern5x314,`Pattern5x004,`Pattern5x129,`Pattern5x074,`Pattern5x073,`Pattern5x094,`Pattern5x160,`Pattern5x109,`Pattern5x228,`Pattern5x212,`LedgerC11,`Pattern5x311,`Pattern5x224,`Pattern5x098,`Pattern5x218,`Pattern5x287,`Pattern5x768,`Pattern5x064,`Pattern5x477,`Pattern5x198,`Pattern5x077,`Pattern5x012,`Pattern5x031,`Pattern5x015,`Pattern5x211,`Pattern5x496,`Pattern5x139,`Pattern5x675,`Pattern5x045,`Pattern5x185,`Pattern5x090,`Pattern5x081,`Pattern5x736,`LedgerC12,`Pattern5x717,`Pattern5x266,`Pattern5x018,`Pattern5x259,`Pattern5x162,`Pattern5x223,`Pattern5x220,`Pattern5x184,`Pattern5x028,`Pattern5x158,`Pattern5x651,`Pattern5x327,`Pattern5x271,`Pattern5x032,`Pattern5x164,`Pattern5x066,`Pattern5x258,`Pattern5x146,`Pattern5x503,`Pattern5x008,`Pattern5x281,`Pattern5x003,`LedgerC13,`Pattern5x277,`Pattern5x111,`Pattern5x493,`Pattern5x239,`Pattern5x013,`Pattern5x485,`Pattern5x285,`Pattern5x490,`Pattern5x241,`Pattern5x055,`Pattern5x759,`Pattern5x123,`Pattern5x471,`Pattern5x328,`Pattern5x091,`Pattern5x246,`Pattern5x054,`Pattern5x261,`Pattern5x131,`Pattern5x215,`Pattern5x263,`Pattern5x118,`LedgerC14,`Pattern5x716,`Pattern5x043,`Pattern5x251,`Pattern5x310,`Pattern5x478,`Pattern5x058,`Pattern5x079,`LedgerC15,`FiveEight,`FullRecords,`Known7,`Known8,`ExtraRecords,`TraceSafety,`SavedTables,`BlockSafety,`LookupSafe,`Residue7,`SevenBook,`Residue8,`ExactKeys,`SignedInput00,`SignedInput01,`SignedInput02,`SignedInput03,`SignedInput04,`SignedInput05,`SignedInput06,`SignedInput07,`SignedInput08,`SignedInput09,`SignedInput10,`SignedInput11,`SignedInput12,`SignedInput13,`SignedInput14,`SignedInput15,`SignedInput16,`SignedInput17,`SignedInput18,`SignedInput19,`SignedInput20,`SignedInput21,`SignedInput22,`SignedInput23,`SignedInput24,`SignedInput25,`SignedInput26,`SignedInput27,`SignedInput28,`SignedInput29,`SignedTables,`ResidualTask].contains (env.header.moduleNames[i.toNat]!)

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
#eval followsBody `Pack104.Worked.eliminant [`Pack104.Worked.factorization,`Pack104.Worked.quadratic,`Pack104.Worked.quartic,`Prime98.impossible]
#eval followsBody `Pack104.knownAvailable [`Pack104.archiveBreakdown,`Pack104.resolved,`Pack104.Known7.verified,`Pack104.Known8.verified,`Pack104.ExtraRecords.verified,`Pack104.available,`Pack104.FullRecords.verified,`Pack104.lookupExists,`Pack104.findKey]
#eval followsBody `Pack104.usedArchive [`Pack104.archiveBreakdown,`Pack104.FullRecords.verified]
#eval followsBody `Pack104.exactRequests [`Pack104.classified,`Pack104.allDemand,`Pack104.demand7,`Pack104.demand8,`Pack104.resolved,`Pack104.Known7.verified,`Pack104.Known8.verified,`Pack104.Residue7.verified,`Pack104.Residue8.verified]
#eval followsBody `Pack104.covered7 [`Pack104.installKeys,`Pack104.shortProof,`Pack104.Known7.verified,`Pack104.lookupExists]
#eval followsBody `Pack104.covered8 [`Pack104.installKeys,`Pack104.FullRecords.verified,`Pack104.Known8.verified,`Pack104.lookupExists]
#eval followsBody `Pack104.exactBank [`Pack104.exactly7,`Pack104.exactly8,`Pack104.remainingIff,`Pack104.supplement,`Pack104.shortProof,`Pack104.FullRecords.verified,`Pack104.Residue7.verified,`Pack104.Residue8.verified]
#eval followsBody `Pack104.Worked.directAll [`Pack104.Worked.direct,`Pack104.Worked.original,`Pack104.Worked.splitCases,`Pack104.Worked.quadratic,`Pack104.Worked.quartic,`Pack104.family,`Pack104.pullBan,`Prime98.impossible]
#eval followsBody `Pack104.minimum [`Pack104.sevenReady,`Pack104.eightReady,`Pack104.supplement,`Pack104.FullRecords.verified,`Pack104.shortProof,`Pack104.Residue7.verified,`Pack104.Residue8.verified,`Pack104.passOrder,`Pack104.passCatalog,`Pack104.passRow,`Pack104.passItem,`Pack104.excludeTrace,`Pack104.excludeTree,`Pack104.excludeLeaf,`Pack104.bankSafe,`Pack104.registerOk,`Pack104.insertOk,`Pack104.matrixOk,`Pack104.completeBan,`Pack104.recover,`Pack104.prepareOk,`Pack104.exchangeOk,`Pack104.oppositeZero,`Pack104.scalarCombine,`Pack104.transfer,`Pack104.indexedZero,`Pack104.coordinatesEq,`Pack104.squareFamily,`Pack104.squareBan,`Pack104.family,`Pack104.pullBan,`Pack104.pullValue,`Pack104.excludes,`Pack104.consequence,`Pack104.evaluateOk,`Pack104.transitionOk,`Pack104.buildOk,`Pack104.derived,`Pack104.beginOk,`Pack104.installOk,`Pack104.imageFits,`Pack104.unitFits,`Pack104.formFits,`Pack104.mixOk,`Pack104.exactValue,`Pack104.readZero,`Pack104.separate,`Pack104.merge,`Pack104.combine,`Checks96.minimum,`Chart99.vanishes,`Chart99.positiveValue,`Prime98.noZero,`Prime98.impossible,`Unary103.result,`Batch101.all,`Pack104.Pattern3x000.verified,`Pack104.Case00011.verified,`Pack104.Case00012.verified,`Pack104.Case00013.verified,`Pack104.Case00014.verified,`Pack104.Case00120.verified,`Pack104.Case01588.verified,`Pack104.Case01589.verified,`Pack104.Case04193.verified,`Pack104.Case04915.verified,`Pack104.Case05004.verified,`Pack104.Case05029.verified,`Pack104.Case05229.verified,`Pack104.Case05475.verified,`Pack104.Case05550.verified,`Pack104.Case05751.verified,`Pack104.Case08775.verified,`Pack104.Case08865.verified,`Pack104.Case09136.verified,`Pack104.Case09410.verified,`Pack104.Case09417.verified,`Pack104.Case09418.verified,`Pack104.Case09708.verified,`Pack104.SquareSet00.verified,`Pack104.LedgerA00.verified,`Pack104.SquareSet01.verified,`Pack104.LedgerA01.verified,`Pack104.SquareSet02.verified,`Pack104.LedgerA02.verified,`Pack104.SquareSet03.verified,`Pack104.SquareSet04.verified,`Pack104.SquareSet05.verified,`Pack104.SquareSet06.verified,`Pack104.LedgerA03.verified,`Pack104.LedgerA04.verified,`Pack104.Pattern3x001.verified,`Pack104.Pattern3x002.verified,`Pack104.Pattern4x000.verified,`Pack104.LedgerA05.verified,`Pack104.Pattern4x001.verified,`Pack104.Pattern4x002.verified,`Pack104.LedgerA06.verified,`Pack104.Pattern4x003.verified,`Pack104.Pattern4x004.verified,`Pack104.LedgerA07.verified,`Pack104.Pattern4x005.verified,`Pack104.Pattern4x006.verified,`Pack104.LedgerA08.verified,`Pack104.Pattern4x007.verified,`Pack104.Pattern4x008.verified,`Pack104.LedgerA09.verified,`Pack104.Pattern4x009.verified,`Pack104.Pattern4x010.verified,`Pack104.LedgerA10.verified,`Pack104.Pattern4x011.verified,`Pack104.Pattern4x012.verified,`Pack104.LedgerA11.verified,`Pack104.Pattern4x013.verified,`Pack104.Pattern4x014.verified,`Pack104.Pattern4x015.verified,`Pack104.LedgerA12.verified,`Pack104.Pattern4x016.verified,`Pack104.Pattern4x017.verified,`Pack104.Pattern4x018.verified,`Pack104.Pattern4x019.verified,`Pack104.LedgerA13.verified,`Pack104.Pattern4x020.verified,`Pack104.Pattern4x021.verified,`Pack104.Pattern4x022.verified,`Pack104.Pattern4x023.verified,`Pack104.Pattern4x024.verified,`Pack104.Pattern4x025.verified,`Pack104.Pattern4x026.verified,`Pack104.Pattern4x027.verified,`Pack104.Pattern4x028.verified,`Pack104.Pattern4x029.verified,`Pack104.LedgerA14.verified,`Pack104.Pattern4x030.verified,`Pack104.Pattern4x031.verified,`Pack104.Pattern4x032.verified,`Pack104.Pattern4x033.verified,`Pack104.Pattern4x034.verified,`Pack104.Pattern4x035.verified,`Pack104.Pattern4x036.verified,`Pack104.Pattern4x037.verified,`Pack104.Pattern4x038.verified,`Pack104.Pattern4x039.verified,`Pack104.Pattern4x040.verified,`Pack104.Pattern4x041.verified,`Pack104.Pattern4x042.verified,`Pack104.Pattern4x043.verified,`Pack104.Pattern4x044.verified,`Pack104.Pattern4x045.verified,`Pack104.Pattern4x046.verified,`Pack104.Pattern4x047.verified,`Pack104.Pattern4x048.verified,`Pack104.Pattern4x049.verified,`Pack104.Pattern4x050.verified,`Pack104.Pattern4x051.verified,`Pack104.LedgerA15.verified,`Pack104.Pattern4x052.verified,`Pack104.Pattern4x053.verified,`Pack104.Pattern4x054.verified,`Pack104.LedgerA16.verified,`Pack104.Pattern5x875.verified,`Pack104.Pattern5x885.verified,`Pack104.Pattern5x884.verified,`Pack104.Pattern5x897.verified,`Pack104.Pattern5x872.verified,`Pack104.Pattern5x879.verified,`Pack104.Pattern5x876.verified,`Pack104.Pattern5x878.verified,`Pack104.Pattern5x846.verified,`Pack104.Pattern5x886.verified,`Pack104.Pattern5x631.verified,`Pack104.Pattern5x882.verified,`Pack104.Pattern5x891.verified,`Pack104.Pattern5x873.verified,`Pack104.Pattern5x887.verified,`Pack104.Pattern5x845.verified,`Pack104.Pattern5x896.verified,`Pack104.Pattern5x877.verified,`Pack104.Pattern5x892.verified,`Pack104.Pattern5x859.verified,`Pack104.Pattern5x802.verified,`Pack104.Pattern5x856.verified,`Pack104.LedgerB00.verified,`Pack104.Pattern5x569.verified,`Pack104.Pattern5x646.verified,`Pack104.Pattern5x575.verified,`Pack104.Pattern5x857.verified,`Pack104.Pattern5x858.verified,`Pack104.Pattern5x559.verified,`Pack104.Pattern5x871.verified,`Pack104.Pattern5x551.verified,`Pack104.Pattern5x552.verified,`Pack104.Pattern5x571.verified,`Pack104.Pattern5x642.verified,`Pack104.Pattern5x795.verified,`Pack104.Pattern5x801.verified,`Pack104.Pattern5x587.verified,`Pack104.Pattern5x527.verified,`Pack104.Pattern5x779.verified,`Pack104.Pattern5x798.verified,`Pack104.Pattern5x810.verified,`Pack104.Pattern5x576.verified,`Pack104.Pattern5x360.verified,`Pack104.Pattern5x865.verified,`Pack104.Pattern5x790.verified,`Pack104.LedgerB01.verified,`Pack104.Pattern5x869.verified,`Pack104.Pattern5x888.verified,`Pack104.Pattern5x342.verified,`Pack104.Pattern5x812.verified,`Pack104.Pattern5x553.verified,`Pack104.Pattern5x358.verified,`Pack104.Pattern5x539.verified,`Pack104.Pattern5x881.verified,`Pack104.Pattern5x395.verified,`Pack104.Pattern5x893.verified,`Pack104.Pattern5x367.verified,`Pack104.Pattern5x380.verified,`Pack104.Pattern5x545.verified,`Pack104.Pattern5x811.verified,`Pack104.Pattern5x451.verified,`Pack104.Pattern5x369.verified,`Pack104.Pattern5x889.verified,`Pack104.Pattern5x822.verified,`Pack104.Pattern5x347.verified,`Pack104.Pattern5x808.verified,`Pack104.Pattern5x537.verified,`Pack104.Pattern5x582.verified,`Pack104.LedgerB02.verified,`Pack104.Pattern5x577.verified,`Pack104.Pattern5x336.verified,`Pack104.Pattern5x820.verified,`Pack104.Pattern5x334.verified,`Pack104.Pattern5x528.verified,`Pack104.Pattern5x448.verified,`Pack104.Pattern5x437.verified,`Pack104.Pattern5x643.verified,`Pack104.Pattern5x578.verified,`Pack104.Pattern5x789.verified,`Pack104.Pattern5x572.verified,`Pack104.Pattern5x426.verified,`Pack104.Pattern5x332.verified,`Pack104.Pattern5x529.verified,`Pack104.Pattern5x791.verified,`Pack104.Pattern5x781.verified,`Pack104.Pattern5x601.verified,`Pack104.Pattern5x640.verified,`Pack104.Pattern5x409.verified,`Pack104.Pattern5x855.verified,`Pack104.Pattern5x431.verified,`Pack104.Pattern5x785.verified,`Pack104.LedgerB03.verified,`Pack104.Pattern5x401.verified,`Pack104.Pattern5x524.verified,`Pack104.Pattern5x819.verified,`Pack104.Pattern5x424.verified,`Pack104.Pattern5x446.verified,`Pack104.Pattern5x441.verified,`Pack104.Pattern5x548.verified,`Pack104.Pattern5x641.verified,`Pack104.Pattern5x411.verified,`Pack104.Pattern5x591.verified,`Pack104.Pattern5x364.verified,`Pack104.Pattern5x370.verified,`Pack104.Pattern5x792.verified,`Pack104.Pattern5x854.verified,`Pack104.Pattern5x433.verified,`Pack104.Pattern5x848.verified,`Pack104.Pattern5x579.verified,`Pack104.Pattern5x777.verified,`Pack104.Pattern5x567.verified,`Pack104.Pattern5x541.verified,`Pack104.Pattern5x349.verified,`Pack104.Pattern5x429.verified,`Pack104.LedgerB04.verified,`Pack104.Pattern5x536.verified,`Pack104.Pattern5x778.verified,`Pack104.Pattern5x449.verified,`Pack104.Pattern5x439.verified,`Pack104.Pattern5x566.verified,`Pack104.Pattern5x435.verified,`Pack104.Pattern5x605.verified,`Pack104.Pattern5x813.verified,`Pack104.Pattern5x868.verified,`Pack104.Pattern5x814.verified,`Pack104.Pattern5x796.verified,`Pack104.Pattern5x407.verified,`Pack104.Pattern5x637.verified,`Pack104.Pattern5x806.verified,`Pack104.Pattern5x647.verified,`Pack104.Pattern5x416.verified,`Pack104.Pattern5x405.verified,`Pack104.Pattern5x596.verified,`Pack104.Pattern5x589.verified,`Pack104.Pattern5x350.verified,`Pack104.Pattern5x530.verified,`Pack104.Pattern5x404.verified,`Pack104.LedgerB05.verified,`Pack104.Pattern5x780.verified,`Pack104.Pattern5x860.verified,`Pack104.Pattern5x434.verified,`Pack104.Pattern5x598.verified,`Pack104.Pattern5x428.verified,`Pack104.Pattern5x389.verified,`Pack104.Pattern5x354.verified,`Pack104.Pattern5x805.verified,`Pack104.Pattern5x883.verified,`Pack104.Pattern5x634.verified,`Pack104.Pattern5x590.verified,`Pack104.Pattern5x574.verified,`Pack104.Pattern5x639.verified,`Pack104.Pattern5x584.verified,`Pack104.Pattern5x344.verified,`Pack104.Pattern5x556.verified,`Pack104.Pattern5x420.verified,`Pack104.Pattern5x593.verified,`Pack104.Pattern5x773.verified,`Pack104.Pattern5x402.verified,`Pack104.Pattern5x368.verified,`Pack104.Pattern5x445.verified,`Pack104.LedgerB06.verified,`Pack104.Pattern5x382.verified,`Pack104.Pattern5x375.verified,`Pack104.Pattern5x864.verified,`Pack104.Pattern5x355.verified,`Pack104.Pattern5x538.verified,`Pack104.Pattern5x391.verified,`Pack104.Pattern5x383.verified,`Pack104.Pattern5x592.verified,`Pack104.Pattern5x638.verified,`Pack104.Pattern5x635.verified,`Pack104.Pattern5x339.verified,`Pack104.Pattern5x644.verified,`Pack104.Pattern5x809.verified,`Pack104.Pattern5x555.verified,`Pack104.Pattern5x345.verified,`Pack104.Pattern5x815.verified,`Pack104.Pattern5x851.verified,`Pack104.Pattern5x867.verified,`Pack104.Pattern5x452.verified,`Pack104.Pattern5x561.verified,`Pack104.Pattern5x547.verified,`Pack104.Pattern5x636.verified,`Pack104.LedgerB07.verified,`Pack104.Pattern5x776.verified,`Pack104.Pattern5x379.verified,`Pack104.Pattern5x565.verified,`Pack104.Pattern5x385.verified,`Pack104.Pattern5x568.verified,`Pack104.Pattern5x408.verified,`Pack104.Pattern5x357.verified,`Pack104.Pattern5x549.verified,`Pack104.Pattern5x583.verified,`Pack104.Pattern5x415.verified,`Pack104.Pattern5x794.verified,`Pack104.Pattern5x554.verified,`Pack104.Pattern5x531.verified,`Pack104.Pattern5x353.verified,`Pack104.Pattern5x546.verified,`Pack104.Pattern5x365.verified,`Pack104.Pattern5x816.verified,`Pack104.Pattern5x521.verified,`Pack104.Pattern5x341.verified,`Pack104.Pattern5x377.verified,`Pack104.Pattern5x606.verified,`Pack104.Pattern5x786.verified,`Pack104.LedgerB08.verified,`Pack104.Pattern5x580.verified,`Pack104.Pattern5x522.verified,`Pack104.Pattern5x436.verified,`Pack104.Pattern5x849.verified,`Pack104.Pattern5x853.verified,`Pack104.Pattern5x585.verified,`Pack104.Pattern5x870.verified,`Pack104.Pattern5x526.verified,`Pack104.Pattern5x558.verified,`Pack104.Pattern5x362.verified,`Pack104.Pattern5x535.verified,`Pack104.Pattern5x392.verified,`Pack104.Pattern5x562.verified,`Pack104.Pattern5x444.verified,`Pack104.Pattern5x774.verified,`Pack104.Pattern5x338.verified,`Pack104.Pattern5x430.verified,`Pack104.Pattern5x372.verified,`Pack104.Pattern5x610.verified,`Pack104.Pattern5x386.verified,`Pack104.Pattern5x563.verified,`Pack104.Pattern5x443.verified,`Pack104.LedgerB09.verified,`Pack104.Pattern5x340.verified,`Pack104.Pattern5x440.verified,`Pack104.Pattern5x880.verified,`Pack104.Pattern5x418.verified,`Pack104.Pattern5x597.verified,`Pack104.Pattern5x356.verified,`Pack104.Pattern5x570.verified,`Pack104.Pattern5x442.verified,`Pack104.Pattern5x821.verified,`Pack104.Pattern5x784.verified,`Pack104.Pattern5x890.verified,`Pack104.Pattern5x343.verified,`Pack104.Pattern5x374.verified,`Pack104.Pattern5x373.verified,`Pack104.Pattern5x852.verified,`Pack104.Pattern5x412.verified,`Pack104.Pattern5x363.verified,`Pack104.Pattern5x632.verified,`Pack104.Pattern5x371.verified,`Pack104.Pattern5x399.verified,`Pack104.Pattern5x604.verified,`Pack104.Pattern5x413.verified,`Pack104.LedgerB10.verified,`Pack104.Pattern5x611.verified,`Pack104.Pattern5x800.verified,`Pack104.Pattern5x534.verified,`Pack104.Pattern5x406.verified,`Pack104.Pattern5x612.verified,`Pack104.Pattern5x581.verified,`Pack104.Pattern5x803.verified,`Pack104.Pattern5x797.verified,`Pack104.Pattern5x523.verified,`Pack104.Pattern5x603.verified,`Pack104.Pattern5x599.verified,`Pack104.Pattern5x387.verified,`Pack104.Pattern5x335.verified,`Pack104.Pattern5x557.verified,`Pack104.Pattern5x894.verified,`Pack104.Pattern5x400.verified,`Pack104.Pattern5x817.verified,`Pack104.Pattern5x633.verified,`Pack104.Pattern5x850.verified,`Pack104.Pattern5x595.verified,`Pack104.Pattern5x422.verified,`Pack104.Pattern5x417.verified,`Pack104.LedgerB11.verified,`Pack104.Pattern5x608.verified,`Pack104.Pattern5x398.verified,`Pack104.Pattern5x333.verified,`Pack104.Pattern5x607.verified,`Pack104.Pattern5x863.verified,`Pack104.Pattern5x818.verified,`Pack104.Pattern5x550.verified,`Pack104.Pattern5x560.verified,`Pack104.Pattern5x384.verified,`Pack104.Pattern5x861.verified,`Pack104.Pattern5x594.verified,`Pack104.Pattern5x346.verified,`Pack104.Pattern5x427.verified,`Pack104.Pattern5x542.verified,`Pack104.Pattern5x586.verified,`Pack104.Pattern5x648.verified,`Pack104.Pattern5x862.verified,`Pack104.Pattern5x419.verified,`Pack104.Pattern5x630.verified,`Pack104.Pattern5x588.verified,`Pack104.Pattern5x782.verified,`Pack104.Pattern5x394.verified,`Pack104.LedgerB12.verified,`Pack104.Pattern5x393.verified,`Pack104.Pattern5x540.verified,`Pack104.Pattern5x421.verified,`Pack104.Pattern5x775.verified,`Pack104.Pattern5x866.verified,`Pack104.Pattern5x396.verified,`Pack104.Pattern5x532.verified,`Pack104.Pattern5x397.verified,`Pack104.Pattern5x337.verified,`Pack104.Pattern5x376.verified,`Pack104.Pattern5x804.verified,`Pack104.Pattern5x823.verified,`Pack104.Pattern5x378.verified,`Pack104.Pattern5x381.verified,`Pack104.Pattern5x609.verified,`Pack104.Pattern5x366.verified,`Pack104.Pattern5x359.verified,`Pack104.Pattern5x787.verified,`Pack104.Pattern5x543.verified,`Pack104.Pattern5x645.verified,`Pack104.Pattern5x432.verified,`Pack104.Pattern5x520.verified,`Pack104.LedgerB13.verified,`Pack104.Pattern5x895.verified,`Pack104.Pattern5x799.verified,`Pack104.Pattern5x438.verified,`Pack104.Pattern5x600.verified,`Pack104.Pattern5x807.verified,`Pack104.Pattern5x564.verified,`Pack104.Pattern5x450.verified,`Pack104.Pattern5x602.verified,`Pack104.Pattern5x793.verified,`Pack104.Pattern5x425.verified,`Pack104.Pattern5x447.verified,`Pack104.Pattern5x352.verified,`Pack104.Pattern5x544.verified,`Pack104.Pattern5x533.verified,`Pack104.Pattern5x525.verified,`Pack104.Pattern5x351.verified,`Pack104.Pattern5x874.verified,`Pack104.Pattern5x847.verified,`Pack104.Pattern5x361.verified,`Pack104.Pattern5x423.verified,`Pack104.Pattern5x788.verified,`Pack104.Pattern5x403.verified,`Pack104.LedgerB14.verified,`Pack104.Pattern5x783.verified,`Pack104.Pattern5x573.verified,`Pack104.Pattern5x390.verified,`Pack104.Pattern5x348.verified,`Pack104.Pattern5x414.verified,`Pack104.Pattern5x388.verified,`Pack104.Pattern5x410.verified,`Pack104.LedgerB15.verified,`Pack104.Pattern5x085.verified,`Pack104.Pattern5x062.verified,`Pack104.Pattern5x735.verified,`Pack104.Pattern5x056.verified,`Pack104.Pattern5x075.verified,`Pack104.Pattern5x206.verified,`Pack104.Pattern5x070.verified,`Pack104.Pattern5x165.verified,`Pack104.Pattern5x166.verified,`Pack104.Pattern5x142.verified,`Pack104.Pattern5x742.verified,`Pack104.Pattern5x495.verified,`Pack104.Pattern5x037.verified,`Pack104.Pattern5x017.verified,`Pack104.Pattern5x229.verified,`Pack104.Pattern5x042.verified,`Pack104.Pattern5x038.verified,`Pack104.Pattern5x243.verified,`Pack104.Pattern5x049.verified,`Pack104.Pattern5x322.verified,`Pack104.Pattern5x152.verified,`Pack104.Pattern5x104.verified,`Pack104.LedgerC00.verified,`Pack104.Pattern5x088.verified,`Pack104.Pattern5x120.verified,`Pack104.Pattern5x151.verified,`Pack104.Pattern5x191.verified,`Pack104.Pattern5x326.verified,`Pack104.Pattern5x116.verified,`Pack104.Pattern5x295.verified,`Pack104.Pattern5x097.verified,`Pack104.Pattern5x746.verified,`Pack104.Pattern5x216.verified,`Pack104.Pattern5x138.verified,`Pack104.Pattern5x177.verified,`Pack104.Pattern5x014.verified,`Pack104.Pattern5x000.verified,`Pack104.Pattern5x052.verified,`Pack104.Pattern5x040.verified,`Pack104.Pattern5x051.verified,`Pack104.Pattern5x274.verified,`Pack104.Pattern5x469.verified,`Pack104.Pattern5x197.verified,`Pack104.Pattern5x128.verified,`Pack104.Pattern5x023.verified,`Pack104.LedgerC01.verified,`Pack104.Pattern5x078.verified,`Pack104.Pattern5x487.verified,`Pack104.Pattern5x154.verified,`Pack104.Pattern5x048.verified,`Pack104.Pattern5x331.verified,`Pack104.Pattern5x148.verified,`Pack104.Pattern5x679.verified,`Pack104.Pattern5x199.verified,`Pack104.Pattern5x161.verified,`Pack104.Pattern5x107.verified,`Pack104.Pattern5x269.verified,`Pack104.Pattern5x275.verified,`Pack104.Pattern5x225.verified,`Pack104.Pattern5x071.verified,`Pack104.Pattern5x315.verified,`Pack104.Pattern5x483.verified,`Pack104.Pattern5x499.verified,`Pack104.Pattern5x297.verified,`Pack104.Pattern5x303.verified,`Pack104.Pattern5x092.verified,`Pack104.Pattern5x237.verified,`Pack104.Pattern5x321.verified,`Pack104.LedgerC02.verified,`Pack104.Pattern5x170.verified,`Pack104.Pattern5x309.verified,`Pack104.Pattern5x009.verified,`Pack104.Pattern5x035.verified,`Pack104.Pattern5x022.verified,`Pack104.Pattern5x494.verified,`Pack104.Pattern5x235.verified,`Pack104.Pattern5x268.verified,`Pack104.Pattern5x238.verified,`Pack104.Pattern5x089.verified,`Pack104.Pattern5x100.verified,`Pack104.Pattern5x036.verified,`Pack104.Pattern5x106.verified,`Pack104.Pattern5x504.verified,`Pack104.Pattern5x480.verified,`Pack104.Pattern5x059.verified,`Pack104.Pattern5x044.verified,`Pack104.Pattern5x156.verified,`Pack104.Pattern5x130.verified,`Pack104.Pattern5x207.verified,`Pack104.Pattern5x227.verified,`Pack104.Pattern5x187.verified,`Pack104.LedgerC03.verified,`Pack104.Pattern5x080.verified,`Pack104.Pattern5x325.verified,`Pack104.Pattern5x242.verified,`Pack104.Pattern5x293.verified,`Pack104.Pattern5x486.verified,`Pack104.Pattern5x101.verified,`Pack104.Pattern5x084.verified,`Pack104.Pattern5x033.verified,`Pack104.Pattern5x313.verified,`Pack104.Pattern5x245.verified,`Pack104.Pattern5x300.verified,`Pack104.Pattern5x329.verified,`Pack104.Pattern5x684.verified,`Pack104.Pattern5x175.verified,`Pack104.Pattern5x068.verified,`Pack104.Pattern5x041.verified,`Pack104.Pattern5x463.verified,`Pack104.Pattern5x122.verified,`Pack104.Pattern5x289.verified,`Pack104.Pattern5x112.verified,`Pack104.Pattern5x114.verified,`Pack104.Pattern5x025.verified,`Pack104.LedgerC04.verified,`Pack104.Pattern5x063.verified,`Pack104.Pattern5x183.verified,`Pack104.Pattern5x252.verified,`Pack104.Pattern5x099.verified,`Pack104.Pattern5x205.verified,`Pack104.Pattern5x050.verified,`Pack104.Pattern5x047.verified,`Pack104.Pattern5x143.verified,`Pack104.Pattern5x195.verified,`Pack104.Pattern5x026.verified,`Pack104.Pattern5x153.verified,`Pack104.Pattern5x103.verified,`Pack104.Pattern5x167.verified,`Pack104.Pattern5x030.verified,`Pack104.Pattern5x144.verified,`Pack104.Pattern5x039.verified,`Pack104.Pattern5x500.verified,`Pack104.Pattern5x505.verified,`Pack104.Pattern5x096.verified,`Pack104.Pattern5x674.verified,`Pack104.Pattern5x011.verified,`Pack104.Pattern5x240.verified,`Pack104.LedgerC05.verified,`Pack104.Pattern5x188.verified,`Pack104.Pattern5x113.verified,`Pack104.Pattern5x155.verified,`Pack104.Pattern5x010.verified,`Pack104.Pattern5x021.verified,`Pack104.Pattern5x200.verified,`Pack104.Pattern5x178.verified,`Pack104.Pattern5x267.verified,`Pack104.Pattern5x307.verified,`Pack104.Pattern5x082.verified,`Pack104.Pattern5x475.verified,`Pack104.Pattern5x149.verified,`Pack104.Pattern5x001.verified,`Pack104.Pattern5x474.verified,`Pack104.Pattern5x201.verified,`Pack104.Pattern5x168.verified,`Pack104.Pattern5x163.verified,`Pack104.Pattern5x110.verified,`Pack104.Pattern5x176.verified,`Pack104.Pattern5x124.verified,`Pack104.Pattern5x147.verified,`Pack104.Pattern5x007.verified,`Pack104.LedgerC06.verified,`Pack104.Pattern5x173.verified,`Pack104.Pattern5x087.verified,`Pack104.Pattern5x272.verified,`Pack104.Pattern5x291.verified,`Pack104.Pattern5x306.verified,`Pack104.Pattern5x108.verified,`Pack104.Pattern5x133.verified,`Pack104.Pattern5x253.verified,`Pack104.Pattern5x255.verified,`Pack104.Pattern5x209.verified,`Pack104.Pattern5x294.verified,`Pack104.Pattern5x519.verified,`Pack104.Pattern5x221.verified,`Pack104.Pattern5x492.verified,`Pack104.Pattern5x189.verified,`Pack104.Pattern5x260.verified,`Pack104.Pattern5x127.verified,`Pack104.Pattern5x517.verified,`Pack104.Pattern5x473.verified,`Pack104.Pattern5x069.verified,`Pack104.Pattern5x467.verified,`Pack104.Pattern5x002.verified,`Pack104.LedgerC07.verified,`Pack104.Pattern5x282.verified,`Pack104.Pattern5x072.verified,`Pack104.Pattern5x479.verified,`Pack104.Pattern5x254.verified,`Pack104.Pattern5x171.verified,`Pack104.Pattern5x019.verified,`Pack104.Pattern5x117.verified,`Pack104.Pattern5x005.verified,`Pack104.Pattern5x174.verified,`Pack104.Pattern5x182.verified,`Pack104.Pattern5x135.verified,`Pack104.Pattern5x150.verified,`Pack104.Pattern5x046.verified,`Pack104.Pattern5x076.verified,`Pack104.Pattern5x086.verified,`Pack104.Pattern5x476.verified,`Pack104.Pattern5x180.verified,`Pack104.Pattern5x290.verified,`Pack104.Pattern5x027.verified,`Pack104.Pattern5x222.verified,`Pack104.Pattern5x102.verified,`Pack104.Pattern5x721.verified,`Pack104.LedgerC08.verified,`Pack104.Pattern5x518.verified,`Pack104.Pattern5x134.verified,`Pack104.Pattern5x137.verified,`Pack104.Pattern5x208.verified,`Pack104.Pattern5x506.verified,`Pack104.Pattern5x460.verified,`Pack104.Pattern5x186.verified,`Pack104.Pattern5x020.verified,`Pack104.Pattern5x145.verified,`Pack104.Pattern5x179.verified,`Pack104.Pattern5x140.verified,`Pack104.Pattern5x286.verified,`Pack104.Pattern5x318.verified,`Pack104.Pattern5x119.verified,`Pack104.Pattern5x016.verified,`Pack104.Pattern5x172.verified,`Pack104.Pattern5x121.verified,`Pack104.Pattern5x125.verified,`Pack104.Pattern5x512.verified,`Pack104.Pattern5x029.verified,`Pack104.Pattern5x095.verified,`Pack104.Pattern5x060.verified,`Pack104.LedgerC09.verified,`Pack104.Pattern5x213.verified,`Pack104.Pattern5x157.verified,`Pack104.Pattern5x159.verified,`Pack104.Pattern5x024.verified,`Pack104.Pattern5x283.verified,`Pack104.Pattern5x115.verified,`Pack104.Pattern5x057.verified,`Pack104.Pattern5x308.verified,`Pack104.Pattern5x105.verified,`Pack104.Pattern5x292.verified,`Pack104.Pattern5x219.verified,`Pack104.Pattern5x141.verified,`Pack104.Pattern5x053.verified,`Pack104.Pattern5x034.verified,`Pack104.Pattern5x210.verified,`Pack104.Pattern5x244.verified,`Pack104.Pattern5x489.verified,`Pack104.Pattern5x132.verified,`Pack104.Pattern5x067.verified,`Pack104.Pattern5x468.verified,`Pack104.Pattern5x323.verified,`Pack104.Pattern5x265.verified,`Pack104.LedgerC10.verified,`Pack104.Pattern5x093.verified,`Pack104.Pattern5x065.verified,`Pack104.Pattern5x061.verified,`Pack104.Pattern5x181.verified,`Pack104.Pattern5x006.verified,`Pack104.Pattern5x136.verified,`Pack104.Pattern5x169.verified,`Pack104.Pattern5x083.verified,`Pack104.Pattern5x270.verified,`Pack104.Pattern5x249.verified,`Pack104.Pattern5x763.verified,`Pack104.Pattern5x324.verified,`Pack104.Pattern5x314.verified,`Pack104.Pattern5x004.verified,`Pack104.Pattern5x129.verified,`Pack104.Pattern5x074.verified,`Pack104.Pattern5x073.verified,`Pack104.Pattern5x094.verified,`Pack104.Pattern5x160.verified,`Pack104.Pattern5x109.verified,`Pack104.Pattern5x228.verified,`Pack104.Pattern5x212.verified,`Pack104.LedgerC11.verified,`Pack104.Pattern5x311.verified,`Pack104.Pattern5x224.verified,`Pack104.Pattern5x098.verified,`Pack104.Pattern5x218.verified,`Pack104.Pattern5x287.verified,`Pack104.Pattern5x768.verified,`Pack104.Pattern5x064.verified,`Pack104.Pattern5x477.verified,`Pack104.Pattern5x198.verified,`Pack104.Pattern5x077.verified,`Pack104.Pattern5x012.verified,`Pack104.Pattern5x031.verified,`Pack104.Pattern5x015.verified,`Pack104.Pattern5x211.verified,`Pack104.Pattern5x496.verified,`Pack104.Pattern5x139.verified,`Pack104.Pattern5x675.verified,`Pack104.Pattern5x045.verified,`Pack104.Pattern5x185.verified,`Pack104.Pattern5x090.verified,`Pack104.Pattern5x081.verified,`Pack104.Pattern5x736.verified,`Pack104.LedgerC12.verified,`Pack104.Pattern5x717.verified,`Pack104.Pattern5x266.verified,`Pack104.Pattern5x018.verified,`Pack104.Pattern5x259.verified,`Pack104.Pattern5x162.verified,`Pack104.Pattern5x223.verified,`Pack104.Pattern5x220.verified,`Pack104.Pattern5x184.verified,`Pack104.Pattern5x028.verified,`Pack104.Pattern5x158.verified,`Pack104.Pattern5x651.verified,`Pack104.Pattern5x327.verified,`Pack104.Pattern5x271.verified,`Pack104.Pattern5x032.verified,`Pack104.Pattern5x164.verified,`Pack104.Pattern5x066.verified,`Pack104.Pattern5x258.verified,`Pack104.Pattern5x146.verified,`Pack104.Pattern5x503.verified,`Pack104.Pattern5x008.verified,`Pack104.Pattern5x281.verified,`Pack104.Pattern5x003.verified,`Pack104.LedgerC13.verified,`Pack104.Pattern5x277.verified,`Pack104.Pattern5x111.verified,`Pack104.Pattern5x493.verified,`Pack104.Pattern5x239.verified,`Pack104.Pattern5x013.verified,`Pack104.Pattern5x485.verified,`Pack104.Pattern5x285.verified,`Pack104.Pattern5x490.verified,`Pack104.Pattern5x241.verified,`Pack104.Pattern5x055.verified,`Pack104.Pattern5x759.verified,`Pack104.Pattern5x123.verified,`Pack104.Pattern5x471.verified,`Pack104.Pattern5x328.verified,`Pack104.Pattern5x091.verified,`Pack104.Pattern5x246.verified,`Pack104.Pattern5x054.verified,`Pack104.Pattern5x261.verified,`Pack104.Pattern5x131.verified,`Pack104.Pattern5x215.verified,`Pack104.Pattern5x263.verified,`Pack104.Pattern5x118.verified,`Pack104.LedgerC14.verified,`Pack104.Pattern5x716.verified,`Pack104.Pattern5x043.verified,`Pack104.Pattern5x251.verified,`Pack104.Pattern5x310.verified,`Pack104.Pattern5x478.verified,`Pack104.Pattern5x058.verified,`Pack104.Pattern5x079.verified,`Pack104.LedgerC15.verified]
#eval followsBody `Pack104.pointwise [`Pack104.restOk,`Pack104.SignedTables.verified,`Pack104.SignedTables.proved,`Pack104.literal,`Pack104.linked,`Pack104.strictSafe,`Pack104.StrictEntries.verified,`Local102.proved,`Pack104.SignedInput00.verified,`Pack104.SignedInput01.verified,`Pack104.SignedInput02.verified,`Pack104.SignedInput03.verified,`Pack104.SignedInput04.verified,`Pack104.SignedInput05.verified,`Pack104.SignedInput06.verified,`Pack104.SignedInput07.verified,`Pack104.SignedInput08.verified,`Pack104.SignedInput09.verified,`Pack104.SignedInput10.verified,`Pack104.SignedInput11.verified,`Pack104.SignedInput12.verified,`Pack104.SignedInput13.verified,`Pack104.SignedInput14.verified,`Pack104.SignedInput15.verified,`Pack104.SignedInput16.verified,`Pack104.SignedInput17.verified,`Pack104.SignedInput18.verified,`Pack104.SignedInput19.verified,`Pack104.SignedInput20.verified,`Pack104.SignedInput21.verified,`Pack104.SignedInput22.verified,`Pack104.SignedInput23.verified,`Pack104.SignedInput24.verified,`Pack104.SignedInput25.verified,`Pack104.SignedInput26.verified,`Pack104.SignedInput27.verified,`Pack104.SignedInput28.verified,`Pack104.SignedInput29.verified]
#eval followsBody `Pack104.available [`Pack104.lookupExists,`Pack104.FullRecords.verified,`Pack104.findKey,`Pack104.bankSafe,`Pack104.impossible]
#eval followsBody `Pack104.outstanding [`Pack104.separateKeys,`Pack104.distinctResidues,`Pack104.Residue7.verified,`Pack104.Residue8.verified,`Pack104.fromCensus,`Pack104.cons]
#eval followsBody `Pack104.FullRecords.distinct [`Pack104.disjointIds,`Pack104.unite,`Pack104.FullRecords.verified,`Pack104.fromCensus,`Pack104.separateKeys]
#eval followsBody `Pack104.unchangedBank [`Pack104.both,`Pack104.ready,`Pack104.recognized,`Pack104.reuse,`Pack104.excludeMember]
#eval followsBody `Pack104.original [`Pack104.minimum,`Pack104.oldRule,`Pack104.legacy,`Sparse97.exclude]
#eval followsBody `Pack104.seven [`Pack104.shortProof,`Pack104.sevenReady,`Pack104.passOrder,`Checks96.seven]
#eval followsBody `Pack104.eight [`Pack104.FullRecords.verified,`Pack104.eightReady,`Pack104.passOrder,`Checks96.eight]
#check Pack104.smallDigit
#print axioms Pack104.smallDigit
#check Pack104.separate
#print axioms Pack104.separate
#check Pack104.readZero
#print axioms Pack104.readZero
#check Pack104.empty
#print axioms Pack104.empty
#check Pack104.unit
#print axioms Pack104.unit
#check Pack104.combine
#print axioms Pack104.combine
#check Pack104.merge
#print axioms Pack104.merge
#check Pack104.product
#print axioms Pack104.product
#check Pack104.exactValue
#print axioms Pack104.exactValue
#check Pack104.nothingFits
#print axioms Pack104.nothingFits
#check Pack104.unitFits
#print axioms Pack104.unitFits
#check Pack104.blendFits
#print axioms Pack104.blendFits
#check Pack104.replaced
#print axioms Pack104.replaced
#check Pack104.imageFits
#print axioms Pack104.imageFits
#check Pack104.rowFits
#print axioms Pack104.rowFits
#check Pack104.formFits
#print axioms Pack104.formFits
#check Pack104.installOk
#print axioms Pack104.installOk
#check Pack104.beginOk
#print axioms Pack104.beginOk
#check Pack104.pickOk
#print axioms Pack104.pickOk
#check Pack104.mixOk
#print axioms Pack104.mixOk
#check Pack104.sumOk
#print axioms Pack104.sumOk
#check Pack104.derived
#print axioms Pack104.derived
#check Pack104.buildOk
#print axioms Pack104.buildOk
#check Pack104.transitionOk
#print axioms Pack104.transitionOk
#check Pack104.evaluateOk
#print axioms Pack104.evaluateOk
#check Pack104.consequence
#print axioms Pack104.consequence
#check Pack104.excludes
#print axioms Pack104.excludes
#check Pack104.legacy
#print axioms Pack104.legacy
#check Pack104.impossible
#print axioms Pack104.impossible
#check Pack104.coordinatesEq
#print axioms Pack104.coordinatesEq
#check Pack104.indexedZero
#print axioms Pack104.indexedZero
#check Pack104.joinZero
#print axioms Pack104.joinZero
#check Pack104.closedZero
#print axioms Pack104.closedZero
#check Pack104.matched
#print axioms Pack104.matched
#check Pack104.append
#print axioms Pack104.append
#check Pack104.keyAppend
#print axioms Pack104.keyAppend
#check Pack104.keyOf
#print axioms Pack104.keyOf
#check Pack104.pullValue
#print axioms Pack104.pullValue
#check Pack104.pullBan
#print axioms Pack104.pullBan
#check Pack104.family
#print axioms Pack104.family
#check Pack104.compressed
#print axioms Pack104.compressed
#check Pack104.Pattern3x000.core
#print axioms Pack104.Pattern3x000.core
#check Pack104.Pattern3x000.tested0
#print axioms Pack104.Pattern3x000.tested0
#check Pack104.Pattern3x000.tested1
#print axioms Pack104.Pattern3x000.tested1
#check Pack104.Pattern3x000.tested2
#print axioms Pack104.Pattern3x000.tested2
#check Pack104.Pattern3x000.tested3
#print axioms Pack104.Pattern3x000.tested3
#check Pack104.Pattern3x000.tested4
#print axioms Pack104.Pattern3x000.tested4
#check Pack104.Pattern3x000.tested5
#print axioms Pack104.Pattern3x000.tested5
#check Pack104.Pattern3x000.verified
#print axioms Pack104.Pattern3x000.verified
#check Pack104.Worked.quadratic
#print axioms Pack104.Worked.quadratic
#check Pack104.Worked.quartic
#print axioms Pack104.Worked.quartic
#check Pack104.Worked.factorization
#print axioms Pack104.Worked.factorization
#check Pack104.Worked.eliminant
#print axioms Pack104.Worked.eliminant
#check Pack104.Worked.splitCases
#print axioms Pack104.Worked.splitCases
#check Pack104.Worked.original
#print axioms Pack104.Worked.original
#check Pack104.Worked.direct
#print axioms Pack104.Worked.direct
#check Pack104.Worked.directAll
#print axioms Pack104.Worked.directAll
#check Pack104.arrangePerm
#print axioms Pack104.arrangePerm
#check Pack104.scalarCombine
#print axioms Pack104.scalarCombine
#check Pack104.oppositeZero
#print axioms Pack104.oppositeZero
#check Pack104.exchangeOk
#print axioms Pack104.exchangeOk
#check Pack104.permute
#print axioms Pack104.permute
#check Pack104.named
#print axioms Pack104.named
#check Pack104.prepareOk
#print axioms Pack104.prepareOk
#check Pack104.recover
#print axioms Pack104.recover
#check Pack104.transfer
#print axioms Pack104.transfer
#check Pack104.completeBan
#print axioms Pack104.completeBan
#check Pack104.matrixOk
#print axioms Pack104.matrixOk
#check Pack104.correctNil
#print axioms Pack104.correctNil
#check Pack104.correctAppend
#print axioms Pack104.correctAppend
#check Pack104.idsAppend
#print axioms Pack104.idsAppend
#check Pack104.insertOk
#print axioms Pack104.insertOk
#check Pack104.registerOk
#print axioms Pack104.registerOk
#check Pack104.singleton
#print axioms Pack104.singleton
#check Pack104.excludeMember
#print axioms Pack104.excludeMember
#check Pack104.rejectMember
#print axioms Pack104.rejectMember
#check Pack104.reuse
#print axioms Pack104.reuse
#check Pack104.cons
#print axioms Pack104.cons
#check Pack104.fromCensus
#print axioms Pack104.fromCensus
#check Pack104.separateKeys
#print axioms Pack104.separateKeys
#check Pack104.unite
#print axioms Pack104.unite
#check Pack104.lengthOf
#print axioms Pack104.lengthOf
#check Pack104.disjointIds
#print axioms Pack104.disjointIds
#check Pack104.Case00011.verified
#print axioms Pack104.Case00011.verified
#check Pack104.Case00012.verified
#print axioms Pack104.Case00012.verified
#check Pack104.Case00013.verified
#print axioms Pack104.Case00013.verified
#check Pack104.Case00014.verified
#print axioms Pack104.Case00014.verified
#check Pack104.Case00120.verified
#print axioms Pack104.Case00120.verified
#check Pack104.Case01588.verified
#print axioms Pack104.Case01588.verified
#check Pack104.Case01589.verified
#print axioms Pack104.Case01589.verified
#check Pack104.Case04193.verified
#print axioms Pack104.Case04193.verified
#check Pack104.Case04915.verified
#print axioms Pack104.Case04915.verified
#check Pack104.Case05004.verified
#print axioms Pack104.Case05004.verified
#check Pack104.Case05029.verified
#print axioms Pack104.Case05029.verified
#check Pack104.Case05229.verified
#print axioms Pack104.Case05229.verified
#check Pack104.Case05475.verified
#print axioms Pack104.Case05475.verified
#check Pack104.Case05550.verified
#print axioms Pack104.Case05550.verified
#check Pack104.Case05751.verified
#print axioms Pack104.Case05751.verified
#check Pack104.Case08775.verified
#print axioms Pack104.Case08775.verified
#check Pack104.Case08865.verified
#print axioms Pack104.Case08865.verified
#check Pack104.Case09136.verified
#print axioms Pack104.Case09136.verified
#check Pack104.Case09410.verified
#print axioms Pack104.Case09410.verified
#check Pack104.Case09417.verified
#print axioms Pack104.Case09417.verified
#check Pack104.Case09418.verified
#print axioms Pack104.Case09418.verified
#check Pack104.Case09708.verified
#print axioms Pack104.Case09708.verified
#check Pack104.StrictEntries.verified
#print axioms Pack104.StrictEntries.verified
#check Pack104.UnaryEntries.proved
#print axioms Pack104.UnaryEntries.proved
#check Pack104.UnaryEntries.verified
#print axioms Pack104.UnaryEntries.verified
#check Pack104.squareBan
#print axioms Pack104.squareBan
#check Pack104.squareFamily
#print axioms Pack104.squareFamily
#check Pack104.SquareSet00.verified
#print axioms Pack104.SquareSet00.verified
#check Pack104.LedgerA00.proved
#print axioms Pack104.LedgerA00.proved
#check Pack104.LedgerA00.verified
#print axioms Pack104.LedgerA00.verified
#check Pack104.SquareSet01.verified
#print axioms Pack104.SquareSet01.verified
#check Pack104.LedgerA01.proved
#print axioms Pack104.LedgerA01.proved
#check Pack104.LedgerA01.verified
#print axioms Pack104.LedgerA01.verified
#check Pack104.SquareSet02.verified
#print axioms Pack104.SquareSet02.verified
#check Pack104.LedgerA02.proved
#print axioms Pack104.LedgerA02.proved
#check Pack104.LedgerA02.verified
#print axioms Pack104.LedgerA02.verified
#check Pack104.SquareSet03.verified
#print axioms Pack104.SquareSet03.verified
#check Pack104.SquareSet04.verified
#print axioms Pack104.SquareSet04.verified
#check Pack104.SquareSet05.verified
#print axioms Pack104.SquareSet05.verified
#check Pack104.SquareSet06.verified
#print axioms Pack104.SquareSet06.verified
#check Pack104.LedgerA03.proved
#print axioms Pack104.LedgerA03.proved
#check Pack104.LedgerA03.verified
#print axioms Pack104.LedgerA03.verified
#check Pack104.LedgerA04.proved
#print axioms Pack104.LedgerA04.proved
#check Pack104.LedgerA04.verified
#print axioms Pack104.LedgerA04.verified
#check Pack104.Pattern3x001.core
#print axioms Pack104.Pattern3x001.core
#check Pack104.Pattern3x001.tested0
#print axioms Pack104.Pattern3x001.tested0
#check Pack104.Pattern3x001.tested1
#print axioms Pack104.Pattern3x001.tested1
#check Pack104.Pattern3x001.verified
#print axioms Pack104.Pattern3x001.verified
#check Pack104.Pattern3x002.core
#print axioms Pack104.Pattern3x002.core
#check Pack104.Pattern3x002.tested0
#print axioms Pack104.Pattern3x002.tested0
#check Pack104.Pattern3x002.verified
#print axioms Pack104.Pattern3x002.verified
#check Pack104.Pattern4x000.core
#print axioms Pack104.Pattern4x000.core
#check Pack104.Pattern4x000.tested0
#print axioms Pack104.Pattern4x000.tested0
#check Pack104.Pattern4x000.tested1
#print axioms Pack104.Pattern4x000.tested1
#check Pack104.Pattern4x000.tested2
#print axioms Pack104.Pattern4x000.tested2
#check Pack104.Pattern4x000.tested3
#print axioms Pack104.Pattern4x000.tested3
#check Pack104.Pattern4x000.tested4
#print axioms Pack104.Pattern4x000.tested4
#check Pack104.Pattern4x000.tested5
#print axioms Pack104.Pattern4x000.tested5
#check Pack104.Pattern4x000.tested6
#print axioms Pack104.Pattern4x000.tested6
#check Pack104.Pattern4x000.tested7
#print axioms Pack104.Pattern4x000.tested7
#check Pack104.Pattern4x000.verified
#print axioms Pack104.Pattern4x000.verified
#check Pack104.LedgerA05.proved
#print axioms Pack104.LedgerA05.proved
#check Pack104.LedgerA05.verified
#print axioms Pack104.LedgerA05.verified
#check Pack104.Pattern4x001.core
#print axioms Pack104.Pattern4x001.core
#check Pack104.Pattern4x001.tested0
#print axioms Pack104.Pattern4x001.tested0
#check Pack104.Pattern4x001.tested1
#print axioms Pack104.Pattern4x001.tested1
#check Pack104.Pattern4x001.tested2
#print axioms Pack104.Pattern4x001.tested2
#check Pack104.Pattern4x001.tested3
#print axioms Pack104.Pattern4x001.tested3
#check Pack104.Pattern4x001.tested4
#print axioms Pack104.Pattern4x001.tested4
#check Pack104.Pattern4x001.tested5
#print axioms Pack104.Pattern4x001.tested5
#check Pack104.Pattern4x001.verified
#print axioms Pack104.Pattern4x001.verified
#check Pack104.Pattern4x002.core
#print axioms Pack104.Pattern4x002.core
#check Pack104.Pattern4x002.tested0
#print axioms Pack104.Pattern4x002.tested0
#check Pack104.Pattern4x002.tested1
#print axioms Pack104.Pattern4x002.tested1
#check Pack104.Pattern4x002.tested2
#print axioms Pack104.Pattern4x002.tested2
#check Pack104.Pattern4x002.tested3
#print axioms Pack104.Pattern4x002.tested3
#check Pack104.Pattern4x002.tested4
#print axioms Pack104.Pattern4x002.tested4
#check Pack104.Pattern4x002.verified
#print axioms Pack104.Pattern4x002.verified
#check Pack104.LedgerA06.proved
#print axioms Pack104.LedgerA06.proved
#check Pack104.LedgerA06.verified
#print axioms Pack104.LedgerA06.verified
#check Pack104.Pattern4x003.core
#print axioms Pack104.Pattern4x003.core
#check Pack104.Pattern4x003.tested0
#print axioms Pack104.Pattern4x003.tested0
#check Pack104.Pattern4x003.tested1
#print axioms Pack104.Pattern4x003.tested1
#check Pack104.Pattern4x003.tested2
#print axioms Pack104.Pattern4x003.tested2
#check Pack104.Pattern4x003.tested3
#print axioms Pack104.Pattern4x003.tested3
#check Pack104.Pattern4x003.verified
#print axioms Pack104.Pattern4x003.verified
#check Pack104.Pattern4x004.core
#print axioms Pack104.Pattern4x004.core
#check Pack104.Pattern4x004.tested0
#print axioms Pack104.Pattern4x004.tested0
#check Pack104.Pattern4x004.tested1
#print axioms Pack104.Pattern4x004.tested1
#check Pack104.Pattern4x004.tested2
#print axioms Pack104.Pattern4x004.tested2
#check Pack104.Pattern4x004.tested3
#print axioms Pack104.Pattern4x004.tested3
#check Pack104.Pattern4x004.verified
#print axioms Pack104.Pattern4x004.verified
#check Pack104.LedgerA07.proved
#print axioms Pack104.LedgerA07.proved
#check Pack104.LedgerA07.verified
#print axioms Pack104.LedgerA07.verified
#check Pack104.Pattern4x005.core
#print axioms Pack104.Pattern4x005.core
#check Pack104.Pattern4x005.tested0
#print axioms Pack104.Pattern4x005.tested0
#check Pack104.Pattern4x005.tested1
#print axioms Pack104.Pattern4x005.tested1
#check Pack104.Pattern4x005.tested2
#print axioms Pack104.Pattern4x005.tested2
#check Pack104.Pattern4x005.tested3
#print axioms Pack104.Pattern4x005.tested3
#check Pack104.Pattern4x005.verified
#print axioms Pack104.Pattern4x005.verified
#check Pack104.Pattern4x006.core
#print axioms Pack104.Pattern4x006.core
#check Pack104.Pattern4x006.tested0
#print axioms Pack104.Pattern4x006.tested0
#check Pack104.Pattern4x006.tested1
#print axioms Pack104.Pattern4x006.tested1
#check Pack104.Pattern4x006.tested2
#print axioms Pack104.Pattern4x006.tested2
#check Pack104.Pattern4x006.tested3
#print axioms Pack104.Pattern4x006.tested3
#check Pack104.Pattern4x006.verified
#print axioms Pack104.Pattern4x006.verified
#check Pack104.LedgerA08.proved
#print axioms Pack104.LedgerA08.proved
#check Pack104.LedgerA08.verified
#print axioms Pack104.LedgerA08.verified
#check Pack104.Pattern4x007.core
#print axioms Pack104.Pattern4x007.core
#check Pack104.Pattern4x007.tested0
#print axioms Pack104.Pattern4x007.tested0
#check Pack104.Pattern4x007.tested1
#print axioms Pack104.Pattern4x007.tested1
#check Pack104.Pattern4x007.tested2
#print axioms Pack104.Pattern4x007.tested2
#check Pack104.Pattern4x007.tested3
#print axioms Pack104.Pattern4x007.tested3
#check Pack104.Pattern4x007.tested4
#print axioms Pack104.Pattern4x007.tested4
#check Pack104.Pattern4x007.verified
#print axioms Pack104.Pattern4x007.verified
#check Pack104.Pattern4x008.core
#print axioms Pack104.Pattern4x008.core
#check Pack104.Pattern4x008.tested0
#print axioms Pack104.Pattern4x008.tested0
#check Pack104.Pattern4x008.tested1
#print axioms Pack104.Pattern4x008.tested1
#check Pack104.Pattern4x008.tested2
#print axioms Pack104.Pattern4x008.tested2
#check Pack104.Pattern4x008.verified
#print axioms Pack104.Pattern4x008.verified
#check Pack104.LedgerA09.proved
#print axioms Pack104.LedgerA09.proved
#check Pack104.LedgerA09.verified
#print axioms Pack104.LedgerA09.verified
#check Pack104.Pattern4x009.core
#print axioms Pack104.Pattern4x009.core
#check Pack104.Pattern4x009.tested0
#print axioms Pack104.Pattern4x009.tested0
#check Pack104.Pattern4x009.tested1
#print axioms Pack104.Pattern4x009.tested1
#check Pack104.Pattern4x009.tested2
#print axioms Pack104.Pattern4x009.tested2
#check Pack104.Pattern4x009.tested3
#print axioms Pack104.Pattern4x009.tested3
#check Pack104.Pattern4x009.verified
#print axioms Pack104.Pattern4x009.verified
#check Pack104.Pattern4x010.core
#print axioms Pack104.Pattern4x010.core
#check Pack104.Pattern4x010.tested0
#print axioms Pack104.Pattern4x010.tested0
#check Pack104.Pattern4x010.tested1
#print axioms Pack104.Pattern4x010.tested1
#check Pack104.Pattern4x010.tested2
#print axioms Pack104.Pattern4x010.tested2
#check Pack104.Pattern4x010.tested3
#print axioms Pack104.Pattern4x010.tested3
#check Pack104.Pattern4x010.tested4
#print axioms Pack104.Pattern4x010.tested4
#check Pack104.Pattern4x010.tested5
#print axioms Pack104.Pattern4x010.tested5
#check Pack104.Pattern4x010.verified
#print axioms Pack104.Pattern4x010.verified
#check Pack104.LedgerA10.proved
#print axioms Pack104.LedgerA10.proved
#check Pack104.LedgerA10.verified
#print axioms Pack104.LedgerA10.verified
#check Pack104.Pattern4x011.core
#print axioms Pack104.Pattern4x011.core
#check Pack104.Pattern4x011.tested0
#print axioms Pack104.Pattern4x011.tested0
#check Pack104.Pattern4x011.tested1
#print axioms Pack104.Pattern4x011.tested1
#check Pack104.Pattern4x011.tested2
#print axioms Pack104.Pattern4x011.tested2
#check Pack104.Pattern4x011.verified
#print axioms Pack104.Pattern4x011.verified
#check Pack104.Pattern4x012.core
#print axioms Pack104.Pattern4x012.core
#check Pack104.Pattern4x012.tested0
#print axioms Pack104.Pattern4x012.tested0
#check Pack104.Pattern4x012.tested1
#print axioms Pack104.Pattern4x012.tested1
#check Pack104.Pattern4x012.tested2
#print axioms Pack104.Pattern4x012.tested2
#check Pack104.Pattern4x012.verified
#print axioms Pack104.Pattern4x012.verified
#check Pack104.LedgerA11.proved
#print axioms Pack104.LedgerA11.proved
#check Pack104.LedgerA11.verified
#print axioms Pack104.LedgerA11.verified
#check Pack104.Pattern4x013.core
#print axioms Pack104.Pattern4x013.core
#check Pack104.Pattern4x013.tested0
#print axioms Pack104.Pattern4x013.tested0
#check Pack104.Pattern4x013.tested1
#print axioms Pack104.Pattern4x013.tested1
#check Pack104.Pattern4x013.tested2
#print axioms Pack104.Pattern4x013.tested2
#check Pack104.Pattern4x013.tested3
#print axioms Pack104.Pattern4x013.tested3
#check Pack104.Pattern4x013.verified
#print axioms Pack104.Pattern4x013.verified
#check Pack104.Pattern4x014.core
#print axioms Pack104.Pattern4x014.core
#check Pack104.Pattern4x014.tested0
#print axioms Pack104.Pattern4x014.tested0
#check Pack104.Pattern4x014.tested1
#print axioms Pack104.Pattern4x014.tested1
#check Pack104.Pattern4x014.tested2
#print axioms Pack104.Pattern4x014.tested2
#check Pack104.Pattern4x014.tested3
#print axioms Pack104.Pattern4x014.tested3
#check Pack104.Pattern4x014.verified
#print axioms Pack104.Pattern4x014.verified
#check Pack104.Pattern4x015.core
#print axioms Pack104.Pattern4x015.core
#check Pack104.Pattern4x015.tested0
#print axioms Pack104.Pattern4x015.tested0
#check Pack104.Pattern4x015.tested1
#print axioms Pack104.Pattern4x015.tested1
#check Pack104.Pattern4x015.tested2
#print axioms Pack104.Pattern4x015.tested2
#check Pack104.Pattern4x015.tested3
#print axioms Pack104.Pattern4x015.tested3
#check Pack104.Pattern4x015.tested4
#print axioms Pack104.Pattern4x015.tested4
#check Pack104.Pattern4x015.verified
#print axioms Pack104.Pattern4x015.verified
#check Pack104.LedgerA12.proved
#print axioms Pack104.LedgerA12.proved
#check Pack104.LedgerA12.verified
#print axioms Pack104.LedgerA12.verified
#check Pack104.Pattern4x016.core
#print axioms Pack104.Pattern4x016.core
#check Pack104.Pattern4x016.tested0
#print axioms Pack104.Pattern4x016.tested0
#check Pack104.Pattern4x016.tested1
#print axioms Pack104.Pattern4x016.tested1
#check Pack104.Pattern4x016.tested2
#print axioms Pack104.Pattern4x016.tested2
#check Pack104.Pattern4x016.verified
#print axioms Pack104.Pattern4x016.verified
#check Pack104.Pattern4x017.core
#print axioms Pack104.Pattern4x017.core
#check Pack104.Pattern4x017.tested0
#print axioms Pack104.Pattern4x017.tested0
#check Pack104.Pattern4x017.tested1
#print axioms Pack104.Pattern4x017.tested1
#check Pack104.Pattern4x017.tested2
#print axioms Pack104.Pattern4x017.tested2
#check Pack104.Pattern4x017.tested3
#print axioms Pack104.Pattern4x017.tested3
#check Pack104.Pattern4x017.tested4
#print axioms Pack104.Pattern4x017.tested4
#check Pack104.Pattern4x017.verified
#print axioms Pack104.Pattern4x017.verified
#check Pack104.Pattern4x018.core
#print axioms Pack104.Pattern4x018.core
#check Pack104.Pattern4x018.tested0
#print axioms Pack104.Pattern4x018.tested0
#check Pack104.Pattern4x018.tested1
#print axioms Pack104.Pattern4x018.tested1
#check Pack104.Pattern4x018.tested2
#print axioms Pack104.Pattern4x018.tested2
#check Pack104.Pattern4x018.tested3
#print axioms Pack104.Pattern4x018.tested3
#check Pack104.Pattern4x018.verified
#print axioms Pack104.Pattern4x018.verified
#check Pack104.Pattern4x019.core
#print axioms Pack104.Pattern4x019.core
#check Pack104.Pattern4x019.tested0
#print axioms Pack104.Pattern4x019.tested0
#check Pack104.Pattern4x019.tested1
#print axioms Pack104.Pattern4x019.tested1
#check Pack104.Pattern4x019.tested2
#print axioms Pack104.Pattern4x019.tested2
#check Pack104.Pattern4x019.verified
#print axioms Pack104.Pattern4x019.verified
#check Pack104.LedgerA13.proved
#print axioms Pack104.LedgerA13.proved
#check Pack104.LedgerA13.verified
#print axioms Pack104.LedgerA13.verified
#check Pack104.Pattern4x020.core
#print axioms Pack104.Pattern4x020.core
#check Pack104.Pattern4x020.tested0
#print axioms Pack104.Pattern4x020.tested0
#check Pack104.Pattern4x020.tested1
#print axioms Pack104.Pattern4x020.tested1
#check Pack104.Pattern4x020.tested2
#print axioms Pack104.Pattern4x020.tested2
#check Pack104.Pattern4x020.verified
#print axioms Pack104.Pattern4x020.verified
#check Pack104.Pattern4x021.core
#print axioms Pack104.Pattern4x021.core
#check Pack104.Pattern4x021.tested0
#print axioms Pack104.Pattern4x021.tested0
#check Pack104.Pattern4x021.tested1
#print axioms Pack104.Pattern4x021.tested1
#check Pack104.Pattern4x021.tested2
#print axioms Pack104.Pattern4x021.tested2
#check Pack104.Pattern4x021.verified
#print axioms Pack104.Pattern4x021.verified
#check Pack104.Pattern4x022.core
#print axioms Pack104.Pattern4x022.core
#check Pack104.Pattern4x022.tested0
#print axioms Pack104.Pattern4x022.tested0
#check Pack104.Pattern4x022.tested1
#print axioms Pack104.Pattern4x022.tested1
#check Pack104.Pattern4x022.verified
#print axioms Pack104.Pattern4x022.verified
#check Pack104.Pattern4x023.core
#print axioms Pack104.Pattern4x023.core
#check Pack104.Pattern4x023.tested0
#print axioms Pack104.Pattern4x023.tested0
#check Pack104.Pattern4x023.tested1
#print axioms Pack104.Pattern4x023.tested1
#check Pack104.Pattern4x023.verified
#print axioms Pack104.Pattern4x023.verified
#check Pack104.Pattern4x024.core
#print axioms Pack104.Pattern4x024.core
#check Pack104.Pattern4x024.tested0
#print axioms Pack104.Pattern4x024.tested0
#check Pack104.Pattern4x024.tested1
#print axioms Pack104.Pattern4x024.tested1
#check Pack104.Pattern4x024.verified
#print axioms Pack104.Pattern4x024.verified
#check Pack104.Pattern4x025.core
#print axioms Pack104.Pattern4x025.core
#check Pack104.Pattern4x025.tested0
#print axioms Pack104.Pattern4x025.tested0
#check Pack104.Pattern4x025.tested1
#print axioms Pack104.Pattern4x025.tested1
#check Pack104.Pattern4x025.verified
#print axioms Pack104.Pattern4x025.verified
#check Pack104.Pattern4x026.core
#print axioms Pack104.Pattern4x026.core
#check Pack104.Pattern4x026.tested0
#print axioms Pack104.Pattern4x026.tested0
#check Pack104.Pattern4x026.tested1
#print axioms Pack104.Pattern4x026.tested1
#check Pack104.Pattern4x026.tested2
#print axioms Pack104.Pattern4x026.tested2
#check Pack104.Pattern4x026.verified
#print axioms Pack104.Pattern4x026.verified
#check Pack104.Pattern4x027.core
#print axioms Pack104.Pattern4x027.core
#check Pack104.Pattern4x027.tested0
#print axioms Pack104.Pattern4x027.tested0
#check Pack104.Pattern4x027.tested1
#print axioms Pack104.Pattern4x027.tested1
#check Pack104.Pattern4x027.verified
#print axioms Pack104.Pattern4x027.verified
#check Pack104.Pattern4x028.core
#print axioms Pack104.Pattern4x028.core
#check Pack104.Pattern4x028.tested0
#print axioms Pack104.Pattern4x028.tested0
#check Pack104.Pattern4x028.tested1
#print axioms Pack104.Pattern4x028.tested1
#check Pack104.Pattern4x028.verified
#print axioms Pack104.Pattern4x028.verified
#check Pack104.Pattern4x029.core
#print axioms Pack104.Pattern4x029.core
#check Pack104.Pattern4x029.tested0
#print axioms Pack104.Pattern4x029.tested0
#check Pack104.Pattern4x029.tested1
#print axioms Pack104.Pattern4x029.tested1
#check Pack104.Pattern4x029.verified
#print axioms Pack104.Pattern4x029.verified
#check Pack104.LedgerA14.proved
#print axioms Pack104.LedgerA14.proved
#check Pack104.LedgerA14.verified
#print axioms Pack104.LedgerA14.verified
#check Pack104.Pattern4x030.core
#print axioms Pack104.Pattern4x030.core
#check Pack104.Pattern4x030.tested0
#print axioms Pack104.Pattern4x030.tested0
#check Pack104.Pattern4x030.tested1
#print axioms Pack104.Pattern4x030.tested1
#check Pack104.Pattern4x030.verified
#print axioms Pack104.Pattern4x030.verified
#check Pack104.Pattern4x031.core
#print axioms Pack104.Pattern4x031.core
#check Pack104.Pattern4x031.tested0
#print axioms Pack104.Pattern4x031.tested0
#check Pack104.Pattern4x031.tested1
#print axioms Pack104.Pattern4x031.tested1
#check Pack104.Pattern4x031.verified
#print axioms Pack104.Pattern4x031.verified
#check Pack104.Pattern4x032.core
#print axioms Pack104.Pattern4x032.core
#check Pack104.Pattern4x032.tested0
#print axioms Pack104.Pattern4x032.tested0
#check Pack104.Pattern4x032.tested1
#print axioms Pack104.Pattern4x032.tested1
#check Pack104.Pattern4x032.verified
#print axioms Pack104.Pattern4x032.verified
#check Pack104.Pattern4x033.core
#print axioms Pack104.Pattern4x033.core
#check Pack104.Pattern4x033.tested0
#print axioms Pack104.Pattern4x033.tested0
#check Pack104.Pattern4x033.tested1
#print axioms Pack104.Pattern4x033.tested1
#check Pack104.Pattern4x033.verified
#print axioms Pack104.Pattern4x033.verified
#check Pack104.Pattern4x034.core
#print axioms Pack104.Pattern4x034.core
#check Pack104.Pattern4x034.tested0
#print axioms Pack104.Pattern4x034.tested0
#check Pack104.Pattern4x034.tested1
#print axioms Pack104.Pattern4x034.tested1
#check Pack104.Pattern4x034.verified
#print axioms Pack104.Pattern4x034.verified
#check Pack104.Pattern4x035.core
#print axioms Pack104.Pattern4x035.core
#check Pack104.Pattern4x035.tested0
#print axioms Pack104.Pattern4x035.tested0
#check Pack104.Pattern4x035.tested1
#print axioms Pack104.Pattern4x035.tested1
#check Pack104.Pattern4x035.verified
#print axioms Pack104.Pattern4x035.verified
#check Pack104.Pattern4x036.core
#print axioms Pack104.Pattern4x036.core
#check Pack104.Pattern4x036.tested0
#print axioms Pack104.Pattern4x036.tested0
#check Pack104.Pattern4x036.tested1
#print axioms Pack104.Pattern4x036.tested1
#check Pack104.Pattern4x036.verified
#print axioms Pack104.Pattern4x036.verified
#check Pack104.Pattern4x037.core
#print axioms Pack104.Pattern4x037.core
#check Pack104.Pattern4x037.tested0
#print axioms Pack104.Pattern4x037.tested0
#check Pack104.Pattern4x037.tested1
#print axioms Pack104.Pattern4x037.tested1
#check Pack104.Pattern4x037.verified
#print axioms Pack104.Pattern4x037.verified
#check Pack104.Pattern4x038.core
#print axioms Pack104.Pattern4x038.core
#check Pack104.Pattern4x038.tested0
#print axioms Pack104.Pattern4x038.tested0
#check Pack104.Pattern4x038.tested1
#print axioms Pack104.Pattern4x038.tested1
#check Pack104.Pattern4x038.verified
#print axioms Pack104.Pattern4x038.verified
#check Pack104.Pattern4x039.core
#print axioms Pack104.Pattern4x039.core
#check Pack104.Pattern4x039.tested0
#print axioms Pack104.Pattern4x039.tested0
#check Pack104.Pattern4x039.tested1
#print axioms Pack104.Pattern4x039.tested1
#check Pack104.Pattern4x039.verified
#print axioms Pack104.Pattern4x039.verified
#check Pack104.Pattern4x040.core
#print axioms Pack104.Pattern4x040.core
#check Pack104.Pattern4x040.tested0
#print axioms Pack104.Pattern4x040.tested0
#check Pack104.Pattern4x040.verified
#print axioms Pack104.Pattern4x040.verified
#check Pack104.Pattern4x041.core
#print axioms Pack104.Pattern4x041.core
#check Pack104.Pattern4x041.tested0
#print axioms Pack104.Pattern4x041.tested0
#check Pack104.Pattern4x041.tested1
#print axioms Pack104.Pattern4x041.tested1
#check Pack104.Pattern4x041.verified
#print axioms Pack104.Pattern4x041.verified
#check Pack104.Pattern4x042.core
#print axioms Pack104.Pattern4x042.core
#check Pack104.Pattern4x042.tested0
#print axioms Pack104.Pattern4x042.tested0
#check Pack104.Pattern4x042.tested1
#print axioms Pack104.Pattern4x042.tested1
#check Pack104.Pattern4x042.verified
#print axioms Pack104.Pattern4x042.verified
#check Pack104.Pattern4x043.core
#print axioms Pack104.Pattern4x043.core
#check Pack104.Pattern4x043.tested0
#print axioms Pack104.Pattern4x043.tested0
#check Pack104.Pattern4x043.verified
#print axioms Pack104.Pattern4x043.verified
#check Pack104.Pattern4x044.core
#print axioms Pack104.Pattern4x044.core
#check Pack104.Pattern4x044.tested0
#print axioms Pack104.Pattern4x044.tested0
#check Pack104.Pattern4x044.verified
#print axioms Pack104.Pattern4x044.verified
#check Pack104.Pattern4x045.core
#print axioms Pack104.Pattern4x045.core
#check Pack104.Pattern4x045.tested0
#print axioms Pack104.Pattern4x045.tested0
#check Pack104.Pattern4x045.verified
#print axioms Pack104.Pattern4x045.verified
#check Pack104.Pattern4x046.core
#print axioms Pack104.Pattern4x046.core
#check Pack104.Pattern4x046.tested0
#print axioms Pack104.Pattern4x046.tested0
#check Pack104.Pattern4x046.verified
#print axioms Pack104.Pattern4x046.verified
#check Pack104.Pattern4x047.core
#print axioms Pack104.Pattern4x047.core
#check Pack104.Pattern4x047.tested0
#print axioms Pack104.Pattern4x047.tested0
#check Pack104.Pattern4x047.verified
#print axioms Pack104.Pattern4x047.verified
#check Pack104.Pattern4x048.core
#print axioms Pack104.Pattern4x048.core
#check Pack104.Pattern4x048.tested0
#print axioms Pack104.Pattern4x048.tested0
#check Pack104.Pattern4x048.verified
#print axioms Pack104.Pattern4x048.verified
#check Pack104.Pattern4x049.core
#print axioms Pack104.Pattern4x049.core
#check Pack104.Pattern4x049.tested0
#print axioms Pack104.Pattern4x049.tested0
#check Pack104.Pattern4x049.verified
#print axioms Pack104.Pattern4x049.verified
#check Pack104.Pattern4x050.core
#print axioms Pack104.Pattern4x050.core
#check Pack104.Pattern4x050.tested0
#print axioms Pack104.Pattern4x050.tested0
#check Pack104.Pattern4x050.verified
#print axioms Pack104.Pattern4x050.verified
#check Pack104.Pattern4x051.core
#print axioms Pack104.Pattern4x051.core
#check Pack104.Pattern4x051.tested0
#print axioms Pack104.Pattern4x051.tested0
#check Pack104.Pattern4x051.verified
#print axioms Pack104.Pattern4x051.verified
#check Pack104.LedgerA15.proved
#print axioms Pack104.LedgerA15.proved
#check Pack104.LedgerA15.verified
#print axioms Pack104.LedgerA15.verified
#check Pack104.Pattern4x052.core
#print axioms Pack104.Pattern4x052.core
#check Pack104.Pattern4x052.tested0
#print axioms Pack104.Pattern4x052.tested0
#check Pack104.Pattern4x052.verified
#print axioms Pack104.Pattern4x052.verified
#check Pack104.Pattern4x053.core
#print axioms Pack104.Pattern4x053.core
#check Pack104.Pattern4x053.tested0
#print axioms Pack104.Pattern4x053.tested0
#check Pack104.Pattern4x053.verified
#print axioms Pack104.Pattern4x053.verified
#check Pack104.Pattern4x054.core
#print axioms Pack104.Pattern4x054.core
#check Pack104.Pattern4x054.tested0
#print axioms Pack104.Pattern4x054.tested0
#check Pack104.Pattern4x054.verified
#print axioms Pack104.Pattern4x054.verified
#check Pack104.LedgerA16.proved
#print axioms Pack104.LedgerA16.proved
#check Pack104.LedgerA16.verified
#print axioms Pack104.LedgerA16.verified
#check Pack104.SmallSystems.verified
#print axioms Pack104.SmallSystems.verified
#check Pack104.SmallSystems.size
#print axioms Pack104.SmallSystems.size
#check Pack104.SmallSystems.distinct
#print axioms Pack104.SmallSystems.distinct
#check Pack104.Pattern5x875.core
#print axioms Pack104.Pattern5x875.core
#check Pack104.Pattern5x875.tested0
#print axioms Pack104.Pattern5x875.tested0
#check Pack104.Pattern5x875.verified
#print axioms Pack104.Pattern5x875.verified
#check Pack104.Pattern5x885.core
#print axioms Pack104.Pattern5x885.core
#check Pack104.Pattern5x885.tested0
#print axioms Pack104.Pattern5x885.tested0
#check Pack104.Pattern5x885.verified
#print axioms Pack104.Pattern5x885.verified
#check Pack104.Pattern5x884.core
#print axioms Pack104.Pattern5x884.core
#check Pack104.Pattern5x884.tested0
#print axioms Pack104.Pattern5x884.tested0
#check Pack104.Pattern5x884.verified
#print axioms Pack104.Pattern5x884.verified
#check Pack104.Pattern5x897.core
#print axioms Pack104.Pattern5x897.core
#check Pack104.Pattern5x897.tested0
#print axioms Pack104.Pattern5x897.tested0
#check Pack104.Pattern5x897.verified
#print axioms Pack104.Pattern5x897.verified
#check Pack104.Pattern5x872.core
#print axioms Pack104.Pattern5x872.core
#check Pack104.Pattern5x872.tested0
#print axioms Pack104.Pattern5x872.tested0
#check Pack104.Pattern5x872.verified
#print axioms Pack104.Pattern5x872.verified
#check Pack104.Pattern5x879.core
#print axioms Pack104.Pattern5x879.core
#check Pack104.Pattern5x879.tested0
#print axioms Pack104.Pattern5x879.tested0
#check Pack104.Pattern5x879.verified
#print axioms Pack104.Pattern5x879.verified
#check Pack104.Pattern5x876.core
#print axioms Pack104.Pattern5x876.core
#check Pack104.Pattern5x876.tested0
#print axioms Pack104.Pattern5x876.tested0
#check Pack104.Pattern5x876.verified
#print axioms Pack104.Pattern5x876.verified
#check Pack104.Pattern5x878.core
#print axioms Pack104.Pattern5x878.core
#check Pack104.Pattern5x878.tested0
#print axioms Pack104.Pattern5x878.tested0
#check Pack104.Pattern5x878.verified
#print axioms Pack104.Pattern5x878.verified
#check Pack104.Pattern5x846.core
#print axioms Pack104.Pattern5x846.core
#check Pack104.Pattern5x846.tested0
#print axioms Pack104.Pattern5x846.tested0
#check Pack104.Pattern5x846.verified
#print axioms Pack104.Pattern5x846.verified
#check Pack104.Pattern5x886.core
#print axioms Pack104.Pattern5x886.core
#check Pack104.Pattern5x886.tested0
#print axioms Pack104.Pattern5x886.tested0
#check Pack104.Pattern5x886.verified
#print axioms Pack104.Pattern5x886.verified
#check Pack104.Pattern5x631.core
#print axioms Pack104.Pattern5x631.core
#check Pack104.Pattern5x631.tested0
#print axioms Pack104.Pattern5x631.tested0
#check Pack104.Pattern5x631.verified
#print axioms Pack104.Pattern5x631.verified
#check Pack104.Pattern5x882.core
#print axioms Pack104.Pattern5x882.core
#check Pack104.Pattern5x882.tested0
#print axioms Pack104.Pattern5x882.tested0
#check Pack104.Pattern5x882.verified
#print axioms Pack104.Pattern5x882.verified
#check Pack104.Pattern5x891.core
#print axioms Pack104.Pattern5x891.core
#check Pack104.Pattern5x891.tested0
#print axioms Pack104.Pattern5x891.tested0
#check Pack104.Pattern5x891.verified
#print axioms Pack104.Pattern5x891.verified
#check Pack104.Pattern5x873.core
#print axioms Pack104.Pattern5x873.core
#check Pack104.Pattern5x873.tested0
#print axioms Pack104.Pattern5x873.tested0
#check Pack104.Pattern5x873.verified
#print axioms Pack104.Pattern5x873.verified
#check Pack104.Pattern5x887.core
#print axioms Pack104.Pattern5x887.core
#check Pack104.Pattern5x887.tested0
#print axioms Pack104.Pattern5x887.tested0
#check Pack104.Pattern5x887.verified
#print axioms Pack104.Pattern5x887.verified
#check Pack104.Pattern5x845.core
#print axioms Pack104.Pattern5x845.core
#check Pack104.Pattern5x845.tested0
#print axioms Pack104.Pattern5x845.tested0
#check Pack104.Pattern5x845.verified
#print axioms Pack104.Pattern5x845.verified
#check Pack104.Pattern5x896.core
#print axioms Pack104.Pattern5x896.core
#check Pack104.Pattern5x896.tested0
#print axioms Pack104.Pattern5x896.tested0
#check Pack104.Pattern5x896.verified
#print axioms Pack104.Pattern5x896.verified
#check Pack104.Pattern5x877.core
#print axioms Pack104.Pattern5x877.core
#check Pack104.Pattern5x877.tested0
#print axioms Pack104.Pattern5x877.tested0
#check Pack104.Pattern5x877.verified
#print axioms Pack104.Pattern5x877.verified
#check Pack104.Pattern5x892.core
#print axioms Pack104.Pattern5x892.core
#check Pack104.Pattern5x892.tested0
#print axioms Pack104.Pattern5x892.tested0
#check Pack104.Pattern5x892.verified
#print axioms Pack104.Pattern5x892.verified
#check Pack104.Pattern5x859.core
#print axioms Pack104.Pattern5x859.core
#check Pack104.Pattern5x859.tested0
#print axioms Pack104.Pattern5x859.tested0
#check Pack104.Pattern5x859.verified
#print axioms Pack104.Pattern5x859.verified
#check Pack104.Pattern5x802.core
#print axioms Pack104.Pattern5x802.core
#check Pack104.Pattern5x802.tested0
#print axioms Pack104.Pattern5x802.tested0
#check Pack104.Pattern5x802.verified
#print axioms Pack104.Pattern5x802.verified
#check Pack104.Pattern5x856.core
#print axioms Pack104.Pattern5x856.core
#check Pack104.Pattern5x856.tested0
#print axioms Pack104.Pattern5x856.tested0
#check Pack104.Pattern5x856.verified
#print axioms Pack104.Pattern5x856.verified
#check Pack104.LedgerB00.proved
#print axioms Pack104.LedgerB00.proved
#check Pack104.LedgerB00.verified
#print axioms Pack104.LedgerB00.verified
#check Pack104.Pattern5x569.core
#print axioms Pack104.Pattern5x569.core
#check Pack104.Pattern5x569.tested0
#print axioms Pack104.Pattern5x569.tested0
#check Pack104.Pattern5x569.verified
#print axioms Pack104.Pattern5x569.verified
#check Pack104.Pattern5x646.core
#print axioms Pack104.Pattern5x646.core
#check Pack104.Pattern5x646.tested0
#print axioms Pack104.Pattern5x646.tested0
#check Pack104.Pattern5x646.verified
#print axioms Pack104.Pattern5x646.verified
#check Pack104.Pattern5x575.core
#print axioms Pack104.Pattern5x575.core
#check Pack104.Pattern5x575.tested0
#print axioms Pack104.Pattern5x575.tested0
#check Pack104.Pattern5x575.verified
#print axioms Pack104.Pattern5x575.verified
#check Pack104.Pattern5x857.core
#print axioms Pack104.Pattern5x857.core
#check Pack104.Pattern5x857.tested0
#print axioms Pack104.Pattern5x857.tested0
#check Pack104.Pattern5x857.verified
#print axioms Pack104.Pattern5x857.verified
#check Pack104.Pattern5x858.core
#print axioms Pack104.Pattern5x858.core
#check Pack104.Pattern5x858.tested0
#print axioms Pack104.Pattern5x858.tested0
#check Pack104.Pattern5x858.verified
#print axioms Pack104.Pattern5x858.verified
#check Pack104.Pattern5x559.core
#print axioms Pack104.Pattern5x559.core
#check Pack104.Pattern5x559.tested0
#print axioms Pack104.Pattern5x559.tested0
#check Pack104.Pattern5x559.verified
#print axioms Pack104.Pattern5x559.verified
#check Pack104.Pattern5x871.core
#print axioms Pack104.Pattern5x871.core
#check Pack104.Pattern5x871.tested0
#print axioms Pack104.Pattern5x871.tested0
#check Pack104.Pattern5x871.verified
#print axioms Pack104.Pattern5x871.verified
#check Pack104.Pattern5x551.core
#print axioms Pack104.Pattern5x551.core
#check Pack104.Pattern5x551.tested0
#print axioms Pack104.Pattern5x551.tested0
#check Pack104.Pattern5x551.verified
#print axioms Pack104.Pattern5x551.verified
#check Pack104.Pattern5x552.core
#print axioms Pack104.Pattern5x552.core
#check Pack104.Pattern5x552.tested0
#print axioms Pack104.Pattern5x552.tested0
#check Pack104.Pattern5x552.verified
#print axioms Pack104.Pattern5x552.verified
#check Pack104.Pattern5x571.core
#print axioms Pack104.Pattern5x571.core
#check Pack104.Pattern5x571.tested0
#print axioms Pack104.Pattern5x571.tested0
#check Pack104.Pattern5x571.verified
#print axioms Pack104.Pattern5x571.verified
#check Pack104.Pattern5x642.core
#print axioms Pack104.Pattern5x642.core
#check Pack104.Pattern5x642.tested0
#print axioms Pack104.Pattern5x642.tested0
#check Pack104.Pattern5x642.verified
#print axioms Pack104.Pattern5x642.verified
#check Pack104.Pattern5x795.core
#print axioms Pack104.Pattern5x795.core
#check Pack104.Pattern5x795.tested0
#print axioms Pack104.Pattern5x795.tested0
#check Pack104.Pattern5x795.verified
#print axioms Pack104.Pattern5x795.verified
#check Pack104.Pattern5x801.core
#print axioms Pack104.Pattern5x801.core
#check Pack104.Pattern5x801.tested0
#print axioms Pack104.Pattern5x801.tested0
#check Pack104.Pattern5x801.verified
#print axioms Pack104.Pattern5x801.verified
#check Pack104.Pattern5x587.core
#print axioms Pack104.Pattern5x587.core
#check Pack104.Pattern5x587.tested0
#print axioms Pack104.Pattern5x587.tested0
#check Pack104.Pattern5x587.verified
#print axioms Pack104.Pattern5x587.verified
#check Pack104.Pattern5x527.core
#print axioms Pack104.Pattern5x527.core
#check Pack104.Pattern5x527.tested0
#print axioms Pack104.Pattern5x527.tested0
#check Pack104.Pattern5x527.verified
#print axioms Pack104.Pattern5x527.verified
#check Pack104.Pattern5x779.core
#print axioms Pack104.Pattern5x779.core
#check Pack104.Pattern5x779.tested0
#print axioms Pack104.Pattern5x779.tested0
#check Pack104.Pattern5x779.verified
#print axioms Pack104.Pattern5x779.verified
#check Pack104.Pattern5x798.core
#print axioms Pack104.Pattern5x798.core
#check Pack104.Pattern5x798.tested0
#print axioms Pack104.Pattern5x798.tested0
#check Pack104.Pattern5x798.verified
#print axioms Pack104.Pattern5x798.verified
#check Pack104.Pattern5x810.core
#print axioms Pack104.Pattern5x810.core
#check Pack104.Pattern5x810.tested0
#print axioms Pack104.Pattern5x810.tested0
#check Pack104.Pattern5x810.verified
#print axioms Pack104.Pattern5x810.verified
#check Pack104.Pattern5x576.core
#print axioms Pack104.Pattern5x576.core
#check Pack104.Pattern5x576.tested0
#print axioms Pack104.Pattern5x576.tested0
#check Pack104.Pattern5x576.verified
#print axioms Pack104.Pattern5x576.verified
#check Pack104.Pattern5x360.core
#print axioms Pack104.Pattern5x360.core
#check Pack104.Pattern5x360.tested0
#print axioms Pack104.Pattern5x360.tested0
#check Pack104.Pattern5x360.verified
#print axioms Pack104.Pattern5x360.verified
#check Pack104.Pattern5x865.core
#print axioms Pack104.Pattern5x865.core
#check Pack104.Pattern5x865.tested0
#print axioms Pack104.Pattern5x865.tested0
#check Pack104.Pattern5x865.verified
#print axioms Pack104.Pattern5x865.verified
#check Pack104.Pattern5x790.core
#print axioms Pack104.Pattern5x790.core
#check Pack104.Pattern5x790.tested0
#print axioms Pack104.Pattern5x790.tested0
#check Pack104.Pattern5x790.verified
#print axioms Pack104.Pattern5x790.verified
#check Pack104.LedgerB01.proved
#print axioms Pack104.LedgerB01.proved
#check Pack104.LedgerB01.verified
#print axioms Pack104.LedgerB01.verified
#check Pack104.Pattern5x869.core
#print axioms Pack104.Pattern5x869.core
#check Pack104.Pattern5x869.tested0
#print axioms Pack104.Pattern5x869.tested0
#check Pack104.Pattern5x869.verified
#print axioms Pack104.Pattern5x869.verified
#check Pack104.Pattern5x888.core
#print axioms Pack104.Pattern5x888.core
#check Pack104.Pattern5x888.tested0
#print axioms Pack104.Pattern5x888.tested0
#check Pack104.Pattern5x888.verified
#print axioms Pack104.Pattern5x888.verified
#check Pack104.Pattern5x342.core
#print axioms Pack104.Pattern5x342.core
#check Pack104.Pattern5x342.tested0
#print axioms Pack104.Pattern5x342.tested0
#check Pack104.Pattern5x342.verified
#print axioms Pack104.Pattern5x342.verified
#check Pack104.Pattern5x812.core
#print axioms Pack104.Pattern5x812.core
#check Pack104.Pattern5x812.tested0
#print axioms Pack104.Pattern5x812.tested0
#check Pack104.Pattern5x812.verified
#print axioms Pack104.Pattern5x812.verified
#check Pack104.Pattern5x553.core
#print axioms Pack104.Pattern5x553.core
#check Pack104.Pattern5x553.tested0
#print axioms Pack104.Pattern5x553.tested0
#check Pack104.Pattern5x553.verified
#print axioms Pack104.Pattern5x553.verified
#check Pack104.Pattern5x358.core
#print axioms Pack104.Pattern5x358.core
#check Pack104.Pattern5x358.tested0
#print axioms Pack104.Pattern5x358.tested0
#check Pack104.Pattern5x358.verified
#print axioms Pack104.Pattern5x358.verified
#check Pack104.Pattern5x539.core
#print axioms Pack104.Pattern5x539.core
#check Pack104.Pattern5x539.tested0
#print axioms Pack104.Pattern5x539.tested0
#check Pack104.Pattern5x539.verified
#print axioms Pack104.Pattern5x539.verified
#check Pack104.Pattern5x881.core
#print axioms Pack104.Pattern5x881.core
#check Pack104.Pattern5x881.tested0
#print axioms Pack104.Pattern5x881.tested0
#check Pack104.Pattern5x881.verified
#print axioms Pack104.Pattern5x881.verified
#check Pack104.Pattern5x395.core
#print axioms Pack104.Pattern5x395.core
#check Pack104.Pattern5x395.tested0
#print axioms Pack104.Pattern5x395.tested0
#check Pack104.Pattern5x395.verified
#print axioms Pack104.Pattern5x395.verified
#check Pack104.Pattern5x893.core
#print axioms Pack104.Pattern5x893.core
#check Pack104.Pattern5x893.tested0
#print axioms Pack104.Pattern5x893.tested0
#check Pack104.Pattern5x893.verified
#print axioms Pack104.Pattern5x893.verified
#check Pack104.Pattern5x367.core
#print axioms Pack104.Pattern5x367.core
#check Pack104.Pattern5x367.tested0
#print axioms Pack104.Pattern5x367.tested0
#check Pack104.Pattern5x367.verified
#print axioms Pack104.Pattern5x367.verified
#check Pack104.Pattern5x380.core
#print axioms Pack104.Pattern5x380.core
#check Pack104.Pattern5x380.tested0
#print axioms Pack104.Pattern5x380.tested0
#check Pack104.Pattern5x380.verified
#print axioms Pack104.Pattern5x380.verified
#check Pack104.Pattern5x545.core
#print axioms Pack104.Pattern5x545.core
#check Pack104.Pattern5x545.tested0
#print axioms Pack104.Pattern5x545.tested0
#check Pack104.Pattern5x545.verified
#print axioms Pack104.Pattern5x545.verified
#check Pack104.Pattern5x811.core
#print axioms Pack104.Pattern5x811.core
#check Pack104.Pattern5x811.tested0
#print axioms Pack104.Pattern5x811.tested0
#check Pack104.Pattern5x811.verified
#print axioms Pack104.Pattern5x811.verified
#check Pack104.Pattern5x451.core
#print axioms Pack104.Pattern5x451.core
#check Pack104.Pattern5x451.tested0
#print axioms Pack104.Pattern5x451.tested0
#check Pack104.Pattern5x451.verified
#print axioms Pack104.Pattern5x451.verified
#check Pack104.Pattern5x369.core
#print axioms Pack104.Pattern5x369.core
#check Pack104.Pattern5x369.tested0
#print axioms Pack104.Pattern5x369.tested0
#check Pack104.Pattern5x369.verified
#print axioms Pack104.Pattern5x369.verified
#check Pack104.Pattern5x889.core
#print axioms Pack104.Pattern5x889.core
#check Pack104.Pattern5x889.tested0
#print axioms Pack104.Pattern5x889.tested0
#check Pack104.Pattern5x889.verified
#print axioms Pack104.Pattern5x889.verified
#check Pack104.Pattern5x822.core
#print axioms Pack104.Pattern5x822.core
#check Pack104.Pattern5x822.tested0
#print axioms Pack104.Pattern5x822.tested0
#check Pack104.Pattern5x822.verified
#print axioms Pack104.Pattern5x822.verified
#check Pack104.Pattern5x347.core
#print axioms Pack104.Pattern5x347.core
#check Pack104.Pattern5x347.tested0
#print axioms Pack104.Pattern5x347.tested0
#check Pack104.Pattern5x347.verified
#print axioms Pack104.Pattern5x347.verified
#check Pack104.Pattern5x808.core
#print axioms Pack104.Pattern5x808.core
#check Pack104.Pattern5x808.tested0
#print axioms Pack104.Pattern5x808.tested0
#check Pack104.Pattern5x808.verified
#print axioms Pack104.Pattern5x808.verified
#check Pack104.Pattern5x537.core
#print axioms Pack104.Pattern5x537.core
#check Pack104.Pattern5x537.tested0
#print axioms Pack104.Pattern5x537.tested0
#check Pack104.Pattern5x537.verified
#print axioms Pack104.Pattern5x537.verified
#check Pack104.Pattern5x582.core
#print axioms Pack104.Pattern5x582.core
#check Pack104.Pattern5x582.tested0
#print axioms Pack104.Pattern5x582.tested0
#check Pack104.Pattern5x582.verified
#print axioms Pack104.Pattern5x582.verified
#check Pack104.LedgerB02.proved
#print axioms Pack104.LedgerB02.proved
#check Pack104.LedgerB02.verified
#print axioms Pack104.LedgerB02.verified
#check Pack104.Pattern5x577.core
#print axioms Pack104.Pattern5x577.core
#check Pack104.Pattern5x577.tested0
#print axioms Pack104.Pattern5x577.tested0
#check Pack104.Pattern5x577.verified
#print axioms Pack104.Pattern5x577.verified
#check Pack104.Pattern5x336.core
#print axioms Pack104.Pattern5x336.core
#check Pack104.Pattern5x336.tested0
#print axioms Pack104.Pattern5x336.tested0
#check Pack104.Pattern5x336.verified
#print axioms Pack104.Pattern5x336.verified
#check Pack104.Pattern5x820.core
#print axioms Pack104.Pattern5x820.core
#check Pack104.Pattern5x820.tested0
#print axioms Pack104.Pattern5x820.tested0
#check Pack104.Pattern5x820.verified
#print axioms Pack104.Pattern5x820.verified
#check Pack104.Pattern5x334.core
#print axioms Pack104.Pattern5x334.core
#check Pack104.Pattern5x334.tested0
#print axioms Pack104.Pattern5x334.tested0
#check Pack104.Pattern5x334.verified
#print axioms Pack104.Pattern5x334.verified
#check Pack104.Pattern5x528.core
#print axioms Pack104.Pattern5x528.core
#check Pack104.Pattern5x528.tested0
#print axioms Pack104.Pattern5x528.tested0
#check Pack104.Pattern5x528.verified
#print axioms Pack104.Pattern5x528.verified
#check Pack104.Pattern5x448.core
#print axioms Pack104.Pattern5x448.core
#check Pack104.Pattern5x448.tested0
#print axioms Pack104.Pattern5x448.tested0
#check Pack104.Pattern5x448.verified
#print axioms Pack104.Pattern5x448.verified
#check Pack104.Pattern5x437.core
#print axioms Pack104.Pattern5x437.core
#check Pack104.Pattern5x437.tested0
#print axioms Pack104.Pattern5x437.tested0
#check Pack104.Pattern5x437.verified
#print axioms Pack104.Pattern5x437.verified
#check Pack104.Pattern5x643.core
#print axioms Pack104.Pattern5x643.core
#check Pack104.Pattern5x643.tested0
#print axioms Pack104.Pattern5x643.tested0
#check Pack104.Pattern5x643.verified
#print axioms Pack104.Pattern5x643.verified
#check Pack104.Pattern5x578.core
#print axioms Pack104.Pattern5x578.core
#check Pack104.Pattern5x578.tested0
#print axioms Pack104.Pattern5x578.tested0
#check Pack104.Pattern5x578.verified
#print axioms Pack104.Pattern5x578.verified
#check Pack104.Pattern5x789.core
#print axioms Pack104.Pattern5x789.core
#check Pack104.Pattern5x789.tested0
#print axioms Pack104.Pattern5x789.tested0
#check Pack104.Pattern5x789.verified
#print axioms Pack104.Pattern5x789.verified
#check Pack104.Pattern5x572.core
#print axioms Pack104.Pattern5x572.core
#check Pack104.Pattern5x572.tested0
#print axioms Pack104.Pattern5x572.tested0
#check Pack104.Pattern5x572.verified
#print axioms Pack104.Pattern5x572.verified
#check Pack104.Pattern5x426.core
#print axioms Pack104.Pattern5x426.core
#check Pack104.Pattern5x426.tested0
#print axioms Pack104.Pattern5x426.tested0
#check Pack104.Pattern5x426.verified
#print axioms Pack104.Pattern5x426.verified
#check Pack104.Pattern5x332.core
#print axioms Pack104.Pattern5x332.core
#check Pack104.Pattern5x332.tested0
#print axioms Pack104.Pattern5x332.tested0
#check Pack104.Pattern5x332.verified
#print axioms Pack104.Pattern5x332.verified
#check Pack104.Pattern5x529.core
#print axioms Pack104.Pattern5x529.core
#check Pack104.Pattern5x529.tested0
#print axioms Pack104.Pattern5x529.tested0
#check Pack104.Pattern5x529.verified
#print axioms Pack104.Pattern5x529.verified
#check Pack104.Pattern5x791.core
#print axioms Pack104.Pattern5x791.core
#check Pack104.Pattern5x791.tested0
#print axioms Pack104.Pattern5x791.tested0
#check Pack104.Pattern5x791.verified
#print axioms Pack104.Pattern5x791.verified
#check Pack104.Pattern5x781.core
#print axioms Pack104.Pattern5x781.core
#check Pack104.Pattern5x781.tested0
#print axioms Pack104.Pattern5x781.tested0
#check Pack104.Pattern5x781.verified
#print axioms Pack104.Pattern5x781.verified
#check Pack104.Pattern5x601.core
#print axioms Pack104.Pattern5x601.core
#check Pack104.Pattern5x601.tested0
#print axioms Pack104.Pattern5x601.tested0
#check Pack104.Pattern5x601.verified
#print axioms Pack104.Pattern5x601.verified
#check Pack104.Pattern5x640.core
#print axioms Pack104.Pattern5x640.core
#check Pack104.Pattern5x640.tested0
#print axioms Pack104.Pattern5x640.tested0
#check Pack104.Pattern5x640.verified
#print axioms Pack104.Pattern5x640.verified
#check Pack104.Pattern5x409.core
#print axioms Pack104.Pattern5x409.core
#check Pack104.Pattern5x409.tested0
#print axioms Pack104.Pattern5x409.tested0
#check Pack104.Pattern5x409.verified
#print axioms Pack104.Pattern5x409.verified
#check Pack104.Pattern5x855.core
#print axioms Pack104.Pattern5x855.core
#check Pack104.Pattern5x855.tested0
#print axioms Pack104.Pattern5x855.tested0
#check Pack104.Pattern5x855.verified
#print axioms Pack104.Pattern5x855.verified
#check Pack104.Pattern5x431.core
#print axioms Pack104.Pattern5x431.core
#check Pack104.Pattern5x431.tested0
#print axioms Pack104.Pattern5x431.tested0
#check Pack104.Pattern5x431.verified
#print axioms Pack104.Pattern5x431.verified
#check Pack104.Pattern5x785.core
#print axioms Pack104.Pattern5x785.core
#check Pack104.Pattern5x785.tested0
#print axioms Pack104.Pattern5x785.tested0
#check Pack104.Pattern5x785.verified
#print axioms Pack104.Pattern5x785.verified
#check Pack104.LedgerB03.proved
#print axioms Pack104.LedgerB03.proved
#check Pack104.LedgerB03.verified
#print axioms Pack104.LedgerB03.verified
#check Pack104.Pattern5x401.core
#print axioms Pack104.Pattern5x401.core
#check Pack104.Pattern5x401.tested0
#print axioms Pack104.Pattern5x401.tested0
#check Pack104.Pattern5x401.verified
#print axioms Pack104.Pattern5x401.verified
#check Pack104.Pattern5x524.core
#print axioms Pack104.Pattern5x524.core
#check Pack104.Pattern5x524.tested0
#print axioms Pack104.Pattern5x524.tested0
#check Pack104.Pattern5x524.verified
#print axioms Pack104.Pattern5x524.verified
#check Pack104.Pattern5x819.core
#print axioms Pack104.Pattern5x819.core
#check Pack104.Pattern5x819.tested0
#print axioms Pack104.Pattern5x819.tested0
#check Pack104.Pattern5x819.verified
#print axioms Pack104.Pattern5x819.verified
#check Pack104.Pattern5x424.core
#print axioms Pack104.Pattern5x424.core
#check Pack104.Pattern5x424.tested0
#print axioms Pack104.Pattern5x424.tested0
#check Pack104.Pattern5x424.verified
#print axioms Pack104.Pattern5x424.verified
#check Pack104.Pattern5x446.core
#print axioms Pack104.Pattern5x446.core
#check Pack104.Pattern5x446.tested0
#print axioms Pack104.Pattern5x446.tested0
#check Pack104.Pattern5x446.verified
#print axioms Pack104.Pattern5x446.verified
#check Pack104.Pattern5x441.core
#print axioms Pack104.Pattern5x441.core
#check Pack104.Pattern5x441.tested0
#print axioms Pack104.Pattern5x441.tested0
#check Pack104.Pattern5x441.verified
#print axioms Pack104.Pattern5x441.verified
#check Pack104.Pattern5x548.core
#print axioms Pack104.Pattern5x548.core
#check Pack104.Pattern5x548.tested0
#print axioms Pack104.Pattern5x548.tested0
#check Pack104.Pattern5x548.verified
#print axioms Pack104.Pattern5x548.verified
#check Pack104.Pattern5x641.core
#print axioms Pack104.Pattern5x641.core
#check Pack104.Pattern5x641.tested0
#print axioms Pack104.Pattern5x641.tested0
#check Pack104.Pattern5x641.verified
#print axioms Pack104.Pattern5x641.verified
#check Pack104.Pattern5x411.core
#print axioms Pack104.Pattern5x411.core
#check Pack104.Pattern5x411.tested0
#print axioms Pack104.Pattern5x411.tested0
#check Pack104.Pattern5x411.verified
#print axioms Pack104.Pattern5x411.verified
#check Pack104.Pattern5x591.core
#print axioms Pack104.Pattern5x591.core
#check Pack104.Pattern5x591.tested0
#print axioms Pack104.Pattern5x591.tested0
#check Pack104.Pattern5x591.verified
#print axioms Pack104.Pattern5x591.verified
#check Pack104.Pattern5x364.core
#print axioms Pack104.Pattern5x364.core
#check Pack104.Pattern5x364.tested0
#print axioms Pack104.Pattern5x364.tested0
#check Pack104.Pattern5x364.verified
#print axioms Pack104.Pattern5x364.verified
#check Pack104.Pattern5x370.core
#print axioms Pack104.Pattern5x370.core
#check Pack104.Pattern5x370.tested0
#print axioms Pack104.Pattern5x370.tested0
#check Pack104.Pattern5x370.verified
#print axioms Pack104.Pattern5x370.verified
#check Pack104.Pattern5x792.core
#print axioms Pack104.Pattern5x792.core
#check Pack104.Pattern5x792.tested0
#print axioms Pack104.Pattern5x792.tested0
#check Pack104.Pattern5x792.verified
#print axioms Pack104.Pattern5x792.verified
#check Pack104.Pattern5x854.core
#print axioms Pack104.Pattern5x854.core
#check Pack104.Pattern5x854.tested0
#print axioms Pack104.Pattern5x854.tested0
#check Pack104.Pattern5x854.verified
#print axioms Pack104.Pattern5x854.verified
#check Pack104.Pattern5x433.core
#print axioms Pack104.Pattern5x433.core
#check Pack104.Pattern5x433.tested0
#print axioms Pack104.Pattern5x433.tested0
#check Pack104.Pattern5x433.verified
#print axioms Pack104.Pattern5x433.verified
#check Pack104.Pattern5x848.core
#print axioms Pack104.Pattern5x848.core
#check Pack104.Pattern5x848.tested0
#print axioms Pack104.Pattern5x848.tested0
#check Pack104.Pattern5x848.verified
#print axioms Pack104.Pattern5x848.verified
#check Pack104.Pattern5x579.core
#print axioms Pack104.Pattern5x579.core
#check Pack104.Pattern5x579.tested0
#print axioms Pack104.Pattern5x579.tested0
#check Pack104.Pattern5x579.verified
#print axioms Pack104.Pattern5x579.verified
#check Pack104.Pattern5x777.core
#print axioms Pack104.Pattern5x777.core
#check Pack104.Pattern5x777.tested0
#print axioms Pack104.Pattern5x777.tested0
#check Pack104.Pattern5x777.verified
#print axioms Pack104.Pattern5x777.verified
#check Pack104.Pattern5x567.core
#print axioms Pack104.Pattern5x567.core
#check Pack104.Pattern5x567.tested0
#print axioms Pack104.Pattern5x567.tested0
#check Pack104.Pattern5x567.verified
#print axioms Pack104.Pattern5x567.verified
#check Pack104.Pattern5x541.core
#print axioms Pack104.Pattern5x541.core
#check Pack104.Pattern5x541.tested0
#print axioms Pack104.Pattern5x541.tested0
#check Pack104.Pattern5x541.verified
#print axioms Pack104.Pattern5x541.verified
#check Pack104.Pattern5x349.core
#print axioms Pack104.Pattern5x349.core
#check Pack104.Pattern5x349.tested0
#print axioms Pack104.Pattern5x349.tested0
#check Pack104.Pattern5x349.verified
#print axioms Pack104.Pattern5x349.verified
#check Pack104.Pattern5x429.core
#print axioms Pack104.Pattern5x429.core
#check Pack104.Pattern5x429.tested0
#print axioms Pack104.Pattern5x429.tested0
#check Pack104.Pattern5x429.verified
#print axioms Pack104.Pattern5x429.verified
#check Pack104.LedgerB04.proved
#print axioms Pack104.LedgerB04.proved
#check Pack104.LedgerB04.verified
#print axioms Pack104.LedgerB04.verified
#check Pack104.Pattern5x536.core
#print axioms Pack104.Pattern5x536.core
#check Pack104.Pattern5x536.tested0
#print axioms Pack104.Pattern5x536.tested0
#check Pack104.Pattern5x536.verified
#print axioms Pack104.Pattern5x536.verified
#check Pack104.Pattern5x778.core
#print axioms Pack104.Pattern5x778.core
#check Pack104.Pattern5x778.tested0
#print axioms Pack104.Pattern5x778.tested0
#check Pack104.Pattern5x778.verified
#print axioms Pack104.Pattern5x778.verified
#check Pack104.Pattern5x449.core
#print axioms Pack104.Pattern5x449.core
#check Pack104.Pattern5x449.tested0
#print axioms Pack104.Pattern5x449.tested0
#check Pack104.Pattern5x449.verified
#print axioms Pack104.Pattern5x449.verified
#check Pack104.Pattern5x439.core
#print axioms Pack104.Pattern5x439.core
#check Pack104.Pattern5x439.tested0
#print axioms Pack104.Pattern5x439.tested0
#check Pack104.Pattern5x439.verified
#print axioms Pack104.Pattern5x439.verified
#check Pack104.Pattern5x566.core
#print axioms Pack104.Pattern5x566.core
#check Pack104.Pattern5x566.tested0
#print axioms Pack104.Pattern5x566.tested0
#check Pack104.Pattern5x566.verified
#print axioms Pack104.Pattern5x566.verified
#check Pack104.Pattern5x435.core
#print axioms Pack104.Pattern5x435.core
#check Pack104.Pattern5x435.tested0
#print axioms Pack104.Pattern5x435.tested0
#check Pack104.Pattern5x435.verified
#print axioms Pack104.Pattern5x435.verified
#check Pack104.Pattern5x605.core
#print axioms Pack104.Pattern5x605.core
#check Pack104.Pattern5x605.tested0
#print axioms Pack104.Pattern5x605.tested0
#check Pack104.Pattern5x605.verified
#print axioms Pack104.Pattern5x605.verified
#check Pack104.Pattern5x813.core
#print axioms Pack104.Pattern5x813.core
#check Pack104.Pattern5x813.tested0
#print axioms Pack104.Pattern5x813.tested0
#check Pack104.Pattern5x813.verified
#print axioms Pack104.Pattern5x813.verified
#check Pack104.Pattern5x868.core
#print axioms Pack104.Pattern5x868.core
#check Pack104.Pattern5x868.tested0
#print axioms Pack104.Pattern5x868.tested0
#check Pack104.Pattern5x868.verified
#print axioms Pack104.Pattern5x868.verified
#check Pack104.Pattern5x814.core
#print axioms Pack104.Pattern5x814.core
#check Pack104.Pattern5x814.tested0
#print axioms Pack104.Pattern5x814.tested0
#check Pack104.Pattern5x814.verified
#print axioms Pack104.Pattern5x814.verified
#check Pack104.Pattern5x796.core
#print axioms Pack104.Pattern5x796.core
#check Pack104.Pattern5x796.tested0
#print axioms Pack104.Pattern5x796.tested0
#check Pack104.Pattern5x796.verified
#print axioms Pack104.Pattern5x796.verified
#check Pack104.Pattern5x407.core
#print axioms Pack104.Pattern5x407.core
#check Pack104.Pattern5x407.tested0
#print axioms Pack104.Pattern5x407.tested0
#check Pack104.Pattern5x407.verified
#print axioms Pack104.Pattern5x407.verified
#check Pack104.Pattern5x637.core
#print axioms Pack104.Pattern5x637.core
#check Pack104.Pattern5x637.tested0
#print axioms Pack104.Pattern5x637.tested0
#check Pack104.Pattern5x637.verified
#print axioms Pack104.Pattern5x637.verified
#check Pack104.Pattern5x806.core
#print axioms Pack104.Pattern5x806.core
#check Pack104.Pattern5x806.tested0
#print axioms Pack104.Pattern5x806.tested0
#check Pack104.Pattern5x806.verified
#print axioms Pack104.Pattern5x806.verified
#check Pack104.Pattern5x647.core
#print axioms Pack104.Pattern5x647.core
#check Pack104.Pattern5x647.tested0
#print axioms Pack104.Pattern5x647.tested0
#check Pack104.Pattern5x647.verified
#print axioms Pack104.Pattern5x647.verified
#check Pack104.Pattern5x416.core
#print axioms Pack104.Pattern5x416.core
#check Pack104.Pattern5x416.tested0
#print axioms Pack104.Pattern5x416.tested0
#check Pack104.Pattern5x416.verified
#print axioms Pack104.Pattern5x416.verified
#check Pack104.Pattern5x405.core
#print axioms Pack104.Pattern5x405.core
#check Pack104.Pattern5x405.tested0
#print axioms Pack104.Pattern5x405.tested0
#check Pack104.Pattern5x405.verified
#print axioms Pack104.Pattern5x405.verified
#check Pack104.Pattern5x596.core
#print axioms Pack104.Pattern5x596.core
#check Pack104.Pattern5x596.tested0
#print axioms Pack104.Pattern5x596.tested0
#check Pack104.Pattern5x596.verified
#print axioms Pack104.Pattern5x596.verified
#check Pack104.Pattern5x589.core
#print axioms Pack104.Pattern5x589.core
#check Pack104.Pattern5x589.tested0
#print axioms Pack104.Pattern5x589.tested0
#check Pack104.Pattern5x589.verified
#print axioms Pack104.Pattern5x589.verified
#check Pack104.Pattern5x350.core
#print axioms Pack104.Pattern5x350.core
#check Pack104.Pattern5x350.tested0
#print axioms Pack104.Pattern5x350.tested0
#check Pack104.Pattern5x350.verified
#print axioms Pack104.Pattern5x350.verified
#check Pack104.Pattern5x530.core
#print axioms Pack104.Pattern5x530.core
#check Pack104.Pattern5x530.tested0
#print axioms Pack104.Pattern5x530.tested0
#check Pack104.Pattern5x530.verified
#print axioms Pack104.Pattern5x530.verified
#check Pack104.Pattern5x404.core
#print axioms Pack104.Pattern5x404.core
#check Pack104.Pattern5x404.tested0
#print axioms Pack104.Pattern5x404.tested0
#check Pack104.Pattern5x404.verified
#print axioms Pack104.Pattern5x404.verified
#check Pack104.LedgerB05.proved
#print axioms Pack104.LedgerB05.proved
#check Pack104.LedgerB05.verified
#print axioms Pack104.LedgerB05.verified
#check Pack104.Pattern5x780.core
#print axioms Pack104.Pattern5x780.core
#check Pack104.Pattern5x780.tested0
#print axioms Pack104.Pattern5x780.tested0
#check Pack104.Pattern5x780.verified
#print axioms Pack104.Pattern5x780.verified
#check Pack104.Pattern5x860.core
#print axioms Pack104.Pattern5x860.core
#check Pack104.Pattern5x860.tested0
#print axioms Pack104.Pattern5x860.tested0
#check Pack104.Pattern5x860.verified
#print axioms Pack104.Pattern5x860.verified
#check Pack104.Pattern5x434.core
#print axioms Pack104.Pattern5x434.core
#check Pack104.Pattern5x434.tested0
#print axioms Pack104.Pattern5x434.tested0
#check Pack104.Pattern5x434.verified
#print axioms Pack104.Pattern5x434.verified
#check Pack104.Pattern5x598.core
#print axioms Pack104.Pattern5x598.core
#check Pack104.Pattern5x598.tested0
#print axioms Pack104.Pattern5x598.tested0
#check Pack104.Pattern5x598.verified
#print axioms Pack104.Pattern5x598.verified
#check Pack104.Pattern5x428.core
#print axioms Pack104.Pattern5x428.core
#check Pack104.Pattern5x428.tested0
#print axioms Pack104.Pattern5x428.tested0
#check Pack104.Pattern5x428.verified
#print axioms Pack104.Pattern5x428.verified
#check Pack104.Pattern5x389.core
#print axioms Pack104.Pattern5x389.core
#check Pack104.Pattern5x389.tested0
#print axioms Pack104.Pattern5x389.tested0
#check Pack104.Pattern5x389.verified
#print axioms Pack104.Pattern5x389.verified
#check Pack104.Pattern5x354.core
#print axioms Pack104.Pattern5x354.core
#check Pack104.Pattern5x354.tested0
#print axioms Pack104.Pattern5x354.tested0
#check Pack104.Pattern5x354.verified
#print axioms Pack104.Pattern5x354.verified
#check Pack104.Pattern5x805.core
#print axioms Pack104.Pattern5x805.core
#check Pack104.Pattern5x805.tested0
#print axioms Pack104.Pattern5x805.tested0
#check Pack104.Pattern5x805.verified
#print axioms Pack104.Pattern5x805.verified
#check Pack104.Pattern5x883.core
#print axioms Pack104.Pattern5x883.core
#check Pack104.Pattern5x883.tested0
#print axioms Pack104.Pattern5x883.tested0
#check Pack104.Pattern5x883.verified
#print axioms Pack104.Pattern5x883.verified
#check Pack104.Pattern5x634.core
#print axioms Pack104.Pattern5x634.core
#check Pack104.Pattern5x634.tested0
#print axioms Pack104.Pattern5x634.tested0
#check Pack104.Pattern5x634.verified
#print axioms Pack104.Pattern5x634.verified
#check Pack104.Pattern5x590.core
#print axioms Pack104.Pattern5x590.core
#check Pack104.Pattern5x590.tested0
#print axioms Pack104.Pattern5x590.tested0
#check Pack104.Pattern5x590.verified
#print axioms Pack104.Pattern5x590.verified
#check Pack104.Pattern5x574.core
#print axioms Pack104.Pattern5x574.core
#check Pack104.Pattern5x574.tested0
#print axioms Pack104.Pattern5x574.tested0
#check Pack104.Pattern5x574.verified
#print axioms Pack104.Pattern5x574.verified
#check Pack104.Pattern5x639.core
#print axioms Pack104.Pattern5x639.core
#check Pack104.Pattern5x639.tested0
#print axioms Pack104.Pattern5x639.tested0
#check Pack104.Pattern5x639.verified
#print axioms Pack104.Pattern5x639.verified
#check Pack104.Pattern5x584.core
#print axioms Pack104.Pattern5x584.core
#check Pack104.Pattern5x584.tested0
#print axioms Pack104.Pattern5x584.tested0
#check Pack104.Pattern5x584.verified
#print axioms Pack104.Pattern5x584.verified
#check Pack104.Pattern5x344.core
#print axioms Pack104.Pattern5x344.core
#check Pack104.Pattern5x344.tested0
#print axioms Pack104.Pattern5x344.tested0
#check Pack104.Pattern5x344.verified
#print axioms Pack104.Pattern5x344.verified
#check Pack104.Pattern5x556.core
#print axioms Pack104.Pattern5x556.core
#check Pack104.Pattern5x556.tested0
#print axioms Pack104.Pattern5x556.tested0
#check Pack104.Pattern5x556.verified
#print axioms Pack104.Pattern5x556.verified
#check Pack104.Pattern5x420.core
#print axioms Pack104.Pattern5x420.core
#check Pack104.Pattern5x420.tested0
#print axioms Pack104.Pattern5x420.tested0
#check Pack104.Pattern5x420.verified
#print axioms Pack104.Pattern5x420.verified
#check Pack104.Pattern5x593.core
#print axioms Pack104.Pattern5x593.core
#check Pack104.Pattern5x593.tested0
#print axioms Pack104.Pattern5x593.tested0
#check Pack104.Pattern5x593.verified
#print axioms Pack104.Pattern5x593.verified
#check Pack104.Pattern5x773.core
#print axioms Pack104.Pattern5x773.core
#check Pack104.Pattern5x773.tested0
#print axioms Pack104.Pattern5x773.tested0
#check Pack104.Pattern5x773.verified
#print axioms Pack104.Pattern5x773.verified
#check Pack104.Pattern5x402.core
#print axioms Pack104.Pattern5x402.core
#check Pack104.Pattern5x402.tested0
#print axioms Pack104.Pattern5x402.tested0
#check Pack104.Pattern5x402.verified
#print axioms Pack104.Pattern5x402.verified
#check Pack104.Pattern5x368.core
#print axioms Pack104.Pattern5x368.core
#check Pack104.Pattern5x368.tested0
#print axioms Pack104.Pattern5x368.tested0
#check Pack104.Pattern5x368.verified
#print axioms Pack104.Pattern5x368.verified
#check Pack104.Pattern5x445.core
#print axioms Pack104.Pattern5x445.core
#check Pack104.Pattern5x445.tested0
#print axioms Pack104.Pattern5x445.tested0
#check Pack104.Pattern5x445.verified
#print axioms Pack104.Pattern5x445.verified
#check Pack104.LedgerB06.proved
#print axioms Pack104.LedgerB06.proved
#check Pack104.LedgerB06.verified
#print axioms Pack104.LedgerB06.verified
#check Pack104.Pattern5x382.core
#print axioms Pack104.Pattern5x382.core
#check Pack104.Pattern5x382.tested0
#print axioms Pack104.Pattern5x382.tested0
#check Pack104.Pattern5x382.verified
#print axioms Pack104.Pattern5x382.verified
#check Pack104.Pattern5x375.core
#print axioms Pack104.Pattern5x375.core
#check Pack104.Pattern5x375.tested0
#print axioms Pack104.Pattern5x375.tested0
#check Pack104.Pattern5x375.verified
#print axioms Pack104.Pattern5x375.verified
#check Pack104.Pattern5x864.core
#print axioms Pack104.Pattern5x864.core
#check Pack104.Pattern5x864.tested0
#print axioms Pack104.Pattern5x864.tested0
#check Pack104.Pattern5x864.verified
#print axioms Pack104.Pattern5x864.verified
#check Pack104.Pattern5x355.core
#print axioms Pack104.Pattern5x355.core
#check Pack104.Pattern5x355.tested0
#print axioms Pack104.Pattern5x355.tested0
#check Pack104.Pattern5x355.verified
#print axioms Pack104.Pattern5x355.verified
#check Pack104.Pattern5x538.core
#print axioms Pack104.Pattern5x538.core
#check Pack104.Pattern5x538.tested0
#print axioms Pack104.Pattern5x538.tested0
#check Pack104.Pattern5x538.verified
#print axioms Pack104.Pattern5x538.verified
#check Pack104.Pattern5x391.core
#print axioms Pack104.Pattern5x391.core
#check Pack104.Pattern5x391.tested0
#print axioms Pack104.Pattern5x391.tested0
#check Pack104.Pattern5x391.verified
#print axioms Pack104.Pattern5x391.verified
#check Pack104.Pattern5x383.core
#print axioms Pack104.Pattern5x383.core
#check Pack104.Pattern5x383.tested0
#print axioms Pack104.Pattern5x383.tested0
#check Pack104.Pattern5x383.verified
#print axioms Pack104.Pattern5x383.verified
#check Pack104.Pattern5x592.core
#print axioms Pack104.Pattern5x592.core
#check Pack104.Pattern5x592.tested0
#print axioms Pack104.Pattern5x592.tested0
#check Pack104.Pattern5x592.verified
#print axioms Pack104.Pattern5x592.verified
#check Pack104.Pattern5x638.core
#print axioms Pack104.Pattern5x638.core
#check Pack104.Pattern5x638.tested0
#print axioms Pack104.Pattern5x638.tested0
#check Pack104.Pattern5x638.verified
#print axioms Pack104.Pattern5x638.verified
#check Pack104.Pattern5x635.core
#print axioms Pack104.Pattern5x635.core
#check Pack104.Pattern5x635.tested0
#print axioms Pack104.Pattern5x635.tested0
#check Pack104.Pattern5x635.verified
#print axioms Pack104.Pattern5x635.verified
#check Pack104.Pattern5x339.core
#print axioms Pack104.Pattern5x339.core
#check Pack104.Pattern5x339.tested0
#print axioms Pack104.Pattern5x339.tested0
#check Pack104.Pattern5x339.verified
#print axioms Pack104.Pattern5x339.verified
#check Pack104.Pattern5x644.core
#print axioms Pack104.Pattern5x644.core
#check Pack104.Pattern5x644.tested0
#print axioms Pack104.Pattern5x644.tested0
#check Pack104.Pattern5x644.verified
#print axioms Pack104.Pattern5x644.verified
#check Pack104.Pattern5x809.core
#print axioms Pack104.Pattern5x809.core
#check Pack104.Pattern5x809.tested0
#print axioms Pack104.Pattern5x809.tested0
#check Pack104.Pattern5x809.verified
#print axioms Pack104.Pattern5x809.verified
#check Pack104.Pattern5x555.core
#print axioms Pack104.Pattern5x555.core
#check Pack104.Pattern5x555.tested0
#print axioms Pack104.Pattern5x555.tested0
#check Pack104.Pattern5x555.verified
#print axioms Pack104.Pattern5x555.verified
#check Pack104.Pattern5x345.core
#print axioms Pack104.Pattern5x345.core
#check Pack104.Pattern5x345.tested0
#print axioms Pack104.Pattern5x345.tested0
#check Pack104.Pattern5x345.verified
#print axioms Pack104.Pattern5x345.verified
#check Pack104.Pattern5x815.core
#print axioms Pack104.Pattern5x815.core
#check Pack104.Pattern5x815.tested0
#print axioms Pack104.Pattern5x815.tested0
#check Pack104.Pattern5x815.verified
#print axioms Pack104.Pattern5x815.verified
#check Pack104.Pattern5x851.core
#print axioms Pack104.Pattern5x851.core
#check Pack104.Pattern5x851.tested0
#print axioms Pack104.Pattern5x851.tested0
#check Pack104.Pattern5x851.verified
#print axioms Pack104.Pattern5x851.verified
#check Pack104.Pattern5x867.core
#print axioms Pack104.Pattern5x867.core
#check Pack104.Pattern5x867.tested0
#print axioms Pack104.Pattern5x867.tested0
#check Pack104.Pattern5x867.verified
#print axioms Pack104.Pattern5x867.verified
#check Pack104.Pattern5x452.core
#print axioms Pack104.Pattern5x452.core
#check Pack104.Pattern5x452.tested0
#print axioms Pack104.Pattern5x452.tested0
#check Pack104.Pattern5x452.verified
#print axioms Pack104.Pattern5x452.verified
#check Pack104.Pattern5x561.core
#print axioms Pack104.Pattern5x561.core
#check Pack104.Pattern5x561.tested0
#print axioms Pack104.Pattern5x561.tested0
#check Pack104.Pattern5x561.verified
#print axioms Pack104.Pattern5x561.verified
#check Pack104.Pattern5x547.core
#print axioms Pack104.Pattern5x547.core
#check Pack104.Pattern5x547.tested0
#print axioms Pack104.Pattern5x547.tested0
#check Pack104.Pattern5x547.verified
#print axioms Pack104.Pattern5x547.verified
#check Pack104.Pattern5x636.core
#print axioms Pack104.Pattern5x636.core
#check Pack104.Pattern5x636.tested0
#print axioms Pack104.Pattern5x636.tested0
#check Pack104.Pattern5x636.verified
#print axioms Pack104.Pattern5x636.verified
#check Pack104.LedgerB07.proved
#print axioms Pack104.LedgerB07.proved
#check Pack104.LedgerB07.verified
#print axioms Pack104.LedgerB07.verified
#check Pack104.Pattern5x776.core
#print axioms Pack104.Pattern5x776.core
#check Pack104.Pattern5x776.tested0
#print axioms Pack104.Pattern5x776.tested0
#check Pack104.Pattern5x776.verified
#print axioms Pack104.Pattern5x776.verified
#check Pack104.Pattern5x379.core
#print axioms Pack104.Pattern5x379.core
#check Pack104.Pattern5x379.tested0
#print axioms Pack104.Pattern5x379.tested0
#check Pack104.Pattern5x379.verified
#print axioms Pack104.Pattern5x379.verified
#check Pack104.Pattern5x565.core
#print axioms Pack104.Pattern5x565.core
#check Pack104.Pattern5x565.tested0
#print axioms Pack104.Pattern5x565.tested0
#check Pack104.Pattern5x565.verified
#print axioms Pack104.Pattern5x565.verified
#check Pack104.Pattern5x385.core
#print axioms Pack104.Pattern5x385.core
#check Pack104.Pattern5x385.tested0
#print axioms Pack104.Pattern5x385.tested0
#check Pack104.Pattern5x385.verified
#print axioms Pack104.Pattern5x385.verified
#check Pack104.Pattern5x568.core
#print axioms Pack104.Pattern5x568.core
#check Pack104.Pattern5x568.tested0
#print axioms Pack104.Pattern5x568.tested0
#check Pack104.Pattern5x568.verified
#print axioms Pack104.Pattern5x568.verified
#check Pack104.Pattern5x408.core
#print axioms Pack104.Pattern5x408.core
#check Pack104.Pattern5x408.tested0
#print axioms Pack104.Pattern5x408.tested0
#check Pack104.Pattern5x408.verified
#print axioms Pack104.Pattern5x408.verified
#check Pack104.Pattern5x357.core
#print axioms Pack104.Pattern5x357.core
#check Pack104.Pattern5x357.tested0
#print axioms Pack104.Pattern5x357.tested0
#check Pack104.Pattern5x357.verified
#print axioms Pack104.Pattern5x357.verified
#check Pack104.Pattern5x549.core
#print axioms Pack104.Pattern5x549.core
#check Pack104.Pattern5x549.tested0
#print axioms Pack104.Pattern5x549.tested0
#check Pack104.Pattern5x549.verified
#print axioms Pack104.Pattern5x549.verified
#check Pack104.Pattern5x583.core
#print axioms Pack104.Pattern5x583.core
#check Pack104.Pattern5x583.tested0
#print axioms Pack104.Pattern5x583.tested0
#check Pack104.Pattern5x583.verified
#print axioms Pack104.Pattern5x583.verified
#check Pack104.Pattern5x415.core
#print axioms Pack104.Pattern5x415.core
#check Pack104.Pattern5x415.tested0
#print axioms Pack104.Pattern5x415.tested0
#check Pack104.Pattern5x415.verified
#print axioms Pack104.Pattern5x415.verified
#check Pack104.Pattern5x794.core
#print axioms Pack104.Pattern5x794.core
#check Pack104.Pattern5x794.tested0
#print axioms Pack104.Pattern5x794.tested0
#check Pack104.Pattern5x794.verified
#print axioms Pack104.Pattern5x794.verified
#check Pack104.Pattern5x554.core
#print axioms Pack104.Pattern5x554.core
#check Pack104.Pattern5x554.tested0
#print axioms Pack104.Pattern5x554.tested0
#check Pack104.Pattern5x554.verified
#print axioms Pack104.Pattern5x554.verified
#check Pack104.Pattern5x531.core
#print axioms Pack104.Pattern5x531.core
#check Pack104.Pattern5x531.tested0
#print axioms Pack104.Pattern5x531.tested0
#check Pack104.Pattern5x531.verified
#print axioms Pack104.Pattern5x531.verified
#check Pack104.Pattern5x353.core
#print axioms Pack104.Pattern5x353.core
#check Pack104.Pattern5x353.tested0
#print axioms Pack104.Pattern5x353.tested0
#check Pack104.Pattern5x353.verified
#print axioms Pack104.Pattern5x353.verified
#check Pack104.Pattern5x546.core
#print axioms Pack104.Pattern5x546.core
#check Pack104.Pattern5x546.tested0
#print axioms Pack104.Pattern5x546.tested0
#check Pack104.Pattern5x546.verified
#print axioms Pack104.Pattern5x546.verified
#check Pack104.Pattern5x365.core
#print axioms Pack104.Pattern5x365.core
#check Pack104.Pattern5x365.tested0
#print axioms Pack104.Pattern5x365.tested0
#check Pack104.Pattern5x365.verified
#print axioms Pack104.Pattern5x365.verified
#check Pack104.Pattern5x816.core
#print axioms Pack104.Pattern5x816.core
#check Pack104.Pattern5x816.tested0
#print axioms Pack104.Pattern5x816.tested0
#check Pack104.Pattern5x816.verified
#print axioms Pack104.Pattern5x816.verified
#check Pack104.Pattern5x521.core
#print axioms Pack104.Pattern5x521.core
#check Pack104.Pattern5x521.tested0
#print axioms Pack104.Pattern5x521.tested0
#check Pack104.Pattern5x521.verified
#print axioms Pack104.Pattern5x521.verified
#check Pack104.Pattern5x341.core
#print axioms Pack104.Pattern5x341.core
#check Pack104.Pattern5x341.tested0
#print axioms Pack104.Pattern5x341.tested0
#check Pack104.Pattern5x341.verified
#print axioms Pack104.Pattern5x341.verified
#check Pack104.Pattern5x377.core
#print axioms Pack104.Pattern5x377.core
#check Pack104.Pattern5x377.tested0
#print axioms Pack104.Pattern5x377.tested0
#check Pack104.Pattern5x377.verified
#print axioms Pack104.Pattern5x377.verified
#check Pack104.Pattern5x606.core
#print axioms Pack104.Pattern5x606.core
#check Pack104.Pattern5x606.tested0
#print axioms Pack104.Pattern5x606.tested0
#check Pack104.Pattern5x606.verified
#print axioms Pack104.Pattern5x606.verified
#check Pack104.Pattern5x786.core
#print axioms Pack104.Pattern5x786.core
#check Pack104.Pattern5x786.tested0
#print axioms Pack104.Pattern5x786.tested0
#check Pack104.Pattern5x786.verified
#print axioms Pack104.Pattern5x786.verified
#check Pack104.LedgerB08.proved
#print axioms Pack104.LedgerB08.proved
#check Pack104.LedgerB08.verified
#print axioms Pack104.LedgerB08.verified
#check Pack104.Pattern5x580.core
#print axioms Pack104.Pattern5x580.core
#check Pack104.Pattern5x580.tested0
#print axioms Pack104.Pattern5x580.tested0
#check Pack104.Pattern5x580.verified
#print axioms Pack104.Pattern5x580.verified
#check Pack104.Pattern5x522.core
#print axioms Pack104.Pattern5x522.core
#check Pack104.Pattern5x522.tested0
#print axioms Pack104.Pattern5x522.tested0
#check Pack104.Pattern5x522.verified
#print axioms Pack104.Pattern5x522.verified
#check Pack104.Pattern5x436.core
#print axioms Pack104.Pattern5x436.core
#check Pack104.Pattern5x436.tested0
#print axioms Pack104.Pattern5x436.tested0
#check Pack104.Pattern5x436.verified
#print axioms Pack104.Pattern5x436.verified
#check Pack104.Pattern5x849.core
#print axioms Pack104.Pattern5x849.core
#check Pack104.Pattern5x849.tested0
#print axioms Pack104.Pattern5x849.tested0
#check Pack104.Pattern5x849.verified
#print axioms Pack104.Pattern5x849.verified
#check Pack104.Pattern5x853.core
#print axioms Pack104.Pattern5x853.core
#check Pack104.Pattern5x853.tested0
#print axioms Pack104.Pattern5x853.tested0
#check Pack104.Pattern5x853.verified
#print axioms Pack104.Pattern5x853.verified
#check Pack104.Pattern5x585.core
#print axioms Pack104.Pattern5x585.core
#check Pack104.Pattern5x585.tested0
#print axioms Pack104.Pattern5x585.tested0
#check Pack104.Pattern5x585.verified
#print axioms Pack104.Pattern5x585.verified
#check Pack104.Pattern5x870.core
#print axioms Pack104.Pattern5x870.core
#check Pack104.Pattern5x870.tested0
#print axioms Pack104.Pattern5x870.tested0
#check Pack104.Pattern5x870.verified
#print axioms Pack104.Pattern5x870.verified
#check Pack104.Pattern5x526.core
#print axioms Pack104.Pattern5x526.core
#check Pack104.Pattern5x526.tested0
#print axioms Pack104.Pattern5x526.tested0
#check Pack104.Pattern5x526.verified
#print axioms Pack104.Pattern5x526.verified
#check Pack104.Pattern5x558.core
#print axioms Pack104.Pattern5x558.core
#check Pack104.Pattern5x558.tested0
#print axioms Pack104.Pattern5x558.tested0
#check Pack104.Pattern5x558.verified
#print axioms Pack104.Pattern5x558.verified
#check Pack104.Pattern5x362.core
#print axioms Pack104.Pattern5x362.core
#check Pack104.Pattern5x362.tested0
#print axioms Pack104.Pattern5x362.tested0
#check Pack104.Pattern5x362.verified
#print axioms Pack104.Pattern5x362.verified
#check Pack104.Pattern5x535.core
#print axioms Pack104.Pattern5x535.core
#check Pack104.Pattern5x535.tested0
#print axioms Pack104.Pattern5x535.tested0
#check Pack104.Pattern5x535.verified
#print axioms Pack104.Pattern5x535.verified
#check Pack104.Pattern5x392.core
#print axioms Pack104.Pattern5x392.core
#check Pack104.Pattern5x392.tested0
#print axioms Pack104.Pattern5x392.tested0
#check Pack104.Pattern5x392.verified
#print axioms Pack104.Pattern5x392.verified
#check Pack104.Pattern5x562.core
#print axioms Pack104.Pattern5x562.core
#check Pack104.Pattern5x562.tested0
#print axioms Pack104.Pattern5x562.tested0
#check Pack104.Pattern5x562.verified
#print axioms Pack104.Pattern5x562.verified
#check Pack104.Pattern5x444.core
#print axioms Pack104.Pattern5x444.core
#check Pack104.Pattern5x444.tested0
#print axioms Pack104.Pattern5x444.tested0
#check Pack104.Pattern5x444.verified
#print axioms Pack104.Pattern5x444.verified
#check Pack104.Pattern5x774.core
#print axioms Pack104.Pattern5x774.core
#check Pack104.Pattern5x774.tested0
#print axioms Pack104.Pattern5x774.tested0
#check Pack104.Pattern5x774.verified
#print axioms Pack104.Pattern5x774.verified
#check Pack104.Pattern5x338.core
#print axioms Pack104.Pattern5x338.core
#check Pack104.Pattern5x338.tested0
#print axioms Pack104.Pattern5x338.tested0
#check Pack104.Pattern5x338.verified
#print axioms Pack104.Pattern5x338.verified
#check Pack104.Pattern5x430.core
#print axioms Pack104.Pattern5x430.core
#check Pack104.Pattern5x430.tested0
#print axioms Pack104.Pattern5x430.tested0
#check Pack104.Pattern5x430.verified
#print axioms Pack104.Pattern5x430.verified
#check Pack104.Pattern5x372.core
#print axioms Pack104.Pattern5x372.core
#check Pack104.Pattern5x372.tested0
#print axioms Pack104.Pattern5x372.tested0
#check Pack104.Pattern5x372.verified
#print axioms Pack104.Pattern5x372.verified
#check Pack104.Pattern5x610.core
#print axioms Pack104.Pattern5x610.core
#check Pack104.Pattern5x610.tested0
#print axioms Pack104.Pattern5x610.tested0
#check Pack104.Pattern5x610.verified
#print axioms Pack104.Pattern5x610.verified
#check Pack104.Pattern5x386.core
#print axioms Pack104.Pattern5x386.core
#check Pack104.Pattern5x386.tested0
#print axioms Pack104.Pattern5x386.tested0
#check Pack104.Pattern5x386.verified
#print axioms Pack104.Pattern5x386.verified
#check Pack104.Pattern5x563.core
#print axioms Pack104.Pattern5x563.core
#check Pack104.Pattern5x563.tested0
#print axioms Pack104.Pattern5x563.tested0
#check Pack104.Pattern5x563.verified
#print axioms Pack104.Pattern5x563.verified
#check Pack104.Pattern5x443.core
#print axioms Pack104.Pattern5x443.core
#check Pack104.Pattern5x443.tested0
#print axioms Pack104.Pattern5x443.tested0
#check Pack104.Pattern5x443.verified
#print axioms Pack104.Pattern5x443.verified
#check Pack104.LedgerB09.proved
#print axioms Pack104.LedgerB09.proved
#check Pack104.LedgerB09.verified
#print axioms Pack104.LedgerB09.verified
#check Pack104.Pattern5x340.core
#print axioms Pack104.Pattern5x340.core
#check Pack104.Pattern5x340.tested0
#print axioms Pack104.Pattern5x340.tested0
#check Pack104.Pattern5x340.verified
#print axioms Pack104.Pattern5x340.verified
#check Pack104.Pattern5x440.core
#print axioms Pack104.Pattern5x440.core
#check Pack104.Pattern5x440.tested0
#print axioms Pack104.Pattern5x440.tested0
#check Pack104.Pattern5x440.verified
#print axioms Pack104.Pattern5x440.verified
#check Pack104.Pattern5x880.core
#print axioms Pack104.Pattern5x880.core
#check Pack104.Pattern5x880.tested0
#print axioms Pack104.Pattern5x880.tested0
#check Pack104.Pattern5x880.verified
#print axioms Pack104.Pattern5x880.verified
#check Pack104.Pattern5x418.core
#print axioms Pack104.Pattern5x418.core
#check Pack104.Pattern5x418.tested0
#print axioms Pack104.Pattern5x418.tested0
#check Pack104.Pattern5x418.verified
#print axioms Pack104.Pattern5x418.verified
#check Pack104.Pattern5x597.core
#print axioms Pack104.Pattern5x597.core
#check Pack104.Pattern5x597.tested0
#print axioms Pack104.Pattern5x597.tested0
#check Pack104.Pattern5x597.verified
#print axioms Pack104.Pattern5x597.verified
#check Pack104.Pattern5x356.core
#print axioms Pack104.Pattern5x356.core
#check Pack104.Pattern5x356.tested0
#print axioms Pack104.Pattern5x356.tested0
#check Pack104.Pattern5x356.verified
#print axioms Pack104.Pattern5x356.verified
#check Pack104.Pattern5x570.core
#print axioms Pack104.Pattern5x570.core
#check Pack104.Pattern5x570.tested0
#print axioms Pack104.Pattern5x570.tested0
#check Pack104.Pattern5x570.verified
#print axioms Pack104.Pattern5x570.verified
#check Pack104.Pattern5x442.core
#print axioms Pack104.Pattern5x442.core
#check Pack104.Pattern5x442.tested0
#print axioms Pack104.Pattern5x442.tested0
#check Pack104.Pattern5x442.verified
#print axioms Pack104.Pattern5x442.verified
#check Pack104.Pattern5x821.core
#print axioms Pack104.Pattern5x821.core
#check Pack104.Pattern5x821.tested0
#print axioms Pack104.Pattern5x821.tested0
#check Pack104.Pattern5x821.verified
#print axioms Pack104.Pattern5x821.verified
#check Pack104.Pattern5x784.core
#print axioms Pack104.Pattern5x784.core
#check Pack104.Pattern5x784.tested0
#print axioms Pack104.Pattern5x784.tested0
#check Pack104.Pattern5x784.verified
#print axioms Pack104.Pattern5x784.verified
#check Pack104.Pattern5x890.core
#print axioms Pack104.Pattern5x890.core
#check Pack104.Pattern5x890.tested0
#print axioms Pack104.Pattern5x890.tested0
#check Pack104.Pattern5x890.verified
#print axioms Pack104.Pattern5x890.verified
#check Pack104.Pattern5x343.core
#print axioms Pack104.Pattern5x343.core
#check Pack104.Pattern5x343.tested0
#print axioms Pack104.Pattern5x343.tested0
#check Pack104.Pattern5x343.verified
#print axioms Pack104.Pattern5x343.verified
#check Pack104.Pattern5x374.core
#print axioms Pack104.Pattern5x374.core
#check Pack104.Pattern5x374.tested0
#print axioms Pack104.Pattern5x374.tested0
#check Pack104.Pattern5x374.verified
#print axioms Pack104.Pattern5x374.verified
#check Pack104.Pattern5x373.core
#print axioms Pack104.Pattern5x373.core
#check Pack104.Pattern5x373.tested0
#print axioms Pack104.Pattern5x373.tested0
#check Pack104.Pattern5x373.verified
#print axioms Pack104.Pattern5x373.verified
#check Pack104.Pattern5x852.core
#print axioms Pack104.Pattern5x852.core
#check Pack104.Pattern5x852.tested0
#print axioms Pack104.Pattern5x852.tested0
#check Pack104.Pattern5x852.verified
#print axioms Pack104.Pattern5x852.verified
#check Pack104.Pattern5x412.core
#print axioms Pack104.Pattern5x412.core
#check Pack104.Pattern5x412.tested0
#print axioms Pack104.Pattern5x412.tested0
#check Pack104.Pattern5x412.verified
#print axioms Pack104.Pattern5x412.verified
#check Pack104.Pattern5x363.core
#print axioms Pack104.Pattern5x363.core
#check Pack104.Pattern5x363.tested0
#print axioms Pack104.Pattern5x363.tested0
#check Pack104.Pattern5x363.verified
#print axioms Pack104.Pattern5x363.verified
#check Pack104.Pattern5x632.core
#print axioms Pack104.Pattern5x632.core
#check Pack104.Pattern5x632.tested0
#print axioms Pack104.Pattern5x632.tested0
#check Pack104.Pattern5x632.verified
#print axioms Pack104.Pattern5x632.verified
#check Pack104.Pattern5x371.core
#print axioms Pack104.Pattern5x371.core
#check Pack104.Pattern5x371.tested0
#print axioms Pack104.Pattern5x371.tested0
#check Pack104.Pattern5x371.verified
#print axioms Pack104.Pattern5x371.verified
#check Pack104.Pattern5x399.core
#print axioms Pack104.Pattern5x399.core
#check Pack104.Pattern5x399.tested0
#print axioms Pack104.Pattern5x399.tested0
#check Pack104.Pattern5x399.verified
#print axioms Pack104.Pattern5x399.verified
#check Pack104.Pattern5x604.core
#print axioms Pack104.Pattern5x604.core
#check Pack104.Pattern5x604.tested0
#print axioms Pack104.Pattern5x604.tested0
#check Pack104.Pattern5x604.verified
#print axioms Pack104.Pattern5x604.verified
#check Pack104.Pattern5x413.core
#print axioms Pack104.Pattern5x413.core
#check Pack104.Pattern5x413.tested0
#print axioms Pack104.Pattern5x413.tested0
#check Pack104.Pattern5x413.verified
#print axioms Pack104.Pattern5x413.verified
#check Pack104.LedgerB10.proved
#print axioms Pack104.LedgerB10.proved
#check Pack104.LedgerB10.verified
#print axioms Pack104.LedgerB10.verified
#check Pack104.Pattern5x611.core
#print axioms Pack104.Pattern5x611.core
#check Pack104.Pattern5x611.tested0
#print axioms Pack104.Pattern5x611.tested0
#check Pack104.Pattern5x611.verified
#print axioms Pack104.Pattern5x611.verified
#check Pack104.Pattern5x800.core
#print axioms Pack104.Pattern5x800.core
#check Pack104.Pattern5x800.tested0
#print axioms Pack104.Pattern5x800.tested0
#check Pack104.Pattern5x800.verified
#print axioms Pack104.Pattern5x800.verified
#check Pack104.Pattern5x534.core
#print axioms Pack104.Pattern5x534.core
#check Pack104.Pattern5x534.tested0
#print axioms Pack104.Pattern5x534.tested0
#check Pack104.Pattern5x534.verified
#print axioms Pack104.Pattern5x534.verified
#check Pack104.Pattern5x406.core
#print axioms Pack104.Pattern5x406.core
#check Pack104.Pattern5x406.tested0
#print axioms Pack104.Pattern5x406.tested0
#check Pack104.Pattern5x406.verified
#print axioms Pack104.Pattern5x406.verified
#check Pack104.Pattern5x612.core
#print axioms Pack104.Pattern5x612.core
#check Pack104.Pattern5x612.tested0
#print axioms Pack104.Pattern5x612.tested0
#check Pack104.Pattern5x612.verified
#print axioms Pack104.Pattern5x612.verified
#check Pack104.Pattern5x581.core
#print axioms Pack104.Pattern5x581.core
#check Pack104.Pattern5x581.tested0
#print axioms Pack104.Pattern5x581.tested0
#check Pack104.Pattern5x581.verified
#print axioms Pack104.Pattern5x581.verified
#check Pack104.Pattern5x803.core
#print axioms Pack104.Pattern5x803.core
#check Pack104.Pattern5x803.tested0
#print axioms Pack104.Pattern5x803.tested0
#check Pack104.Pattern5x803.verified
#print axioms Pack104.Pattern5x803.verified
#check Pack104.Pattern5x797.core
#print axioms Pack104.Pattern5x797.core
#check Pack104.Pattern5x797.tested0
#print axioms Pack104.Pattern5x797.tested0
#check Pack104.Pattern5x797.verified
#print axioms Pack104.Pattern5x797.verified
#check Pack104.Pattern5x523.core
#print axioms Pack104.Pattern5x523.core
#check Pack104.Pattern5x523.tested0
#print axioms Pack104.Pattern5x523.tested0
#check Pack104.Pattern5x523.verified
#print axioms Pack104.Pattern5x523.verified
#check Pack104.Pattern5x603.core
#print axioms Pack104.Pattern5x603.core
#check Pack104.Pattern5x603.tested0
#print axioms Pack104.Pattern5x603.tested0
#check Pack104.Pattern5x603.verified
#print axioms Pack104.Pattern5x603.verified
#check Pack104.Pattern5x599.core
#print axioms Pack104.Pattern5x599.core
#check Pack104.Pattern5x599.tested0
#print axioms Pack104.Pattern5x599.tested0
#check Pack104.Pattern5x599.verified
#print axioms Pack104.Pattern5x599.verified
#check Pack104.Pattern5x387.core
#print axioms Pack104.Pattern5x387.core
#check Pack104.Pattern5x387.tested0
#print axioms Pack104.Pattern5x387.tested0
#check Pack104.Pattern5x387.verified
#print axioms Pack104.Pattern5x387.verified
#check Pack104.Pattern5x335.core
#print axioms Pack104.Pattern5x335.core
#check Pack104.Pattern5x335.tested0
#print axioms Pack104.Pattern5x335.tested0
#check Pack104.Pattern5x335.verified
#print axioms Pack104.Pattern5x335.verified
#check Pack104.Pattern5x557.core
#print axioms Pack104.Pattern5x557.core
#check Pack104.Pattern5x557.tested0
#print axioms Pack104.Pattern5x557.tested0
#check Pack104.Pattern5x557.verified
#print axioms Pack104.Pattern5x557.verified
#check Pack104.Pattern5x894.core
#print axioms Pack104.Pattern5x894.core
#check Pack104.Pattern5x894.tested0
#print axioms Pack104.Pattern5x894.tested0
#check Pack104.Pattern5x894.verified
#print axioms Pack104.Pattern5x894.verified
#check Pack104.Pattern5x400.core
#print axioms Pack104.Pattern5x400.core
#check Pack104.Pattern5x400.tested0
#print axioms Pack104.Pattern5x400.tested0
#check Pack104.Pattern5x400.verified
#print axioms Pack104.Pattern5x400.verified
#check Pack104.Pattern5x817.core
#print axioms Pack104.Pattern5x817.core
#check Pack104.Pattern5x817.tested0
#print axioms Pack104.Pattern5x817.tested0
#check Pack104.Pattern5x817.verified
#print axioms Pack104.Pattern5x817.verified
#check Pack104.Pattern5x633.core
#print axioms Pack104.Pattern5x633.core
#check Pack104.Pattern5x633.tested0
#print axioms Pack104.Pattern5x633.tested0
#check Pack104.Pattern5x633.verified
#print axioms Pack104.Pattern5x633.verified
#check Pack104.Pattern5x850.core
#print axioms Pack104.Pattern5x850.core
#check Pack104.Pattern5x850.tested0
#print axioms Pack104.Pattern5x850.tested0
#check Pack104.Pattern5x850.verified
#print axioms Pack104.Pattern5x850.verified
#check Pack104.Pattern5x595.core
#print axioms Pack104.Pattern5x595.core
#check Pack104.Pattern5x595.tested0
#print axioms Pack104.Pattern5x595.tested0
#check Pack104.Pattern5x595.verified
#print axioms Pack104.Pattern5x595.verified
#check Pack104.Pattern5x422.core
#print axioms Pack104.Pattern5x422.core
#check Pack104.Pattern5x422.tested0
#print axioms Pack104.Pattern5x422.tested0
#check Pack104.Pattern5x422.verified
#print axioms Pack104.Pattern5x422.verified
#check Pack104.Pattern5x417.core
#print axioms Pack104.Pattern5x417.core
#check Pack104.Pattern5x417.tested0
#print axioms Pack104.Pattern5x417.tested0
#check Pack104.Pattern5x417.verified
#print axioms Pack104.Pattern5x417.verified
#check Pack104.LedgerB11.proved
#print axioms Pack104.LedgerB11.proved
#check Pack104.LedgerB11.verified
#print axioms Pack104.LedgerB11.verified
#check Pack104.Pattern5x608.core
#print axioms Pack104.Pattern5x608.core
#check Pack104.Pattern5x608.tested0
#print axioms Pack104.Pattern5x608.tested0
#check Pack104.Pattern5x608.verified
#print axioms Pack104.Pattern5x608.verified
#check Pack104.Pattern5x398.core
#print axioms Pack104.Pattern5x398.core
#check Pack104.Pattern5x398.tested0
#print axioms Pack104.Pattern5x398.tested0
#check Pack104.Pattern5x398.verified
#print axioms Pack104.Pattern5x398.verified
#check Pack104.Pattern5x333.core
#print axioms Pack104.Pattern5x333.core
#check Pack104.Pattern5x333.tested0
#print axioms Pack104.Pattern5x333.tested0
#check Pack104.Pattern5x333.verified
#print axioms Pack104.Pattern5x333.verified
#check Pack104.Pattern5x607.core
#print axioms Pack104.Pattern5x607.core
#check Pack104.Pattern5x607.tested0
#print axioms Pack104.Pattern5x607.tested0
#check Pack104.Pattern5x607.verified
#print axioms Pack104.Pattern5x607.verified
#check Pack104.Pattern5x863.core
#print axioms Pack104.Pattern5x863.core
#check Pack104.Pattern5x863.tested0
#print axioms Pack104.Pattern5x863.tested0
#check Pack104.Pattern5x863.verified
#print axioms Pack104.Pattern5x863.verified
#check Pack104.Pattern5x818.core
#print axioms Pack104.Pattern5x818.core
#check Pack104.Pattern5x818.tested0
#print axioms Pack104.Pattern5x818.tested0
#check Pack104.Pattern5x818.verified
#print axioms Pack104.Pattern5x818.verified
#check Pack104.Pattern5x550.core
#print axioms Pack104.Pattern5x550.core
#check Pack104.Pattern5x550.tested0
#print axioms Pack104.Pattern5x550.tested0
#check Pack104.Pattern5x550.verified
#print axioms Pack104.Pattern5x550.verified
#check Pack104.Pattern5x560.core
#print axioms Pack104.Pattern5x560.core
#check Pack104.Pattern5x560.tested0
#print axioms Pack104.Pattern5x560.tested0
#check Pack104.Pattern5x560.verified
#print axioms Pack104.Pattern5x560.verified
#check Pack104.Pattern5x384.core
#print axioms Pack104.Pattern5x384.core
#check Pack104.Pattern5x384.tested0
#print axioms Pack104.Pattern5x384.tested0
#check Pack104.Pattern5x384.verified
#print axioms Pack104.Pattern5x384.verified
#check Pack104.Pattern5x861.core
#print axioms Pack104.Pattern5x861.core
#check Pack104.Pattern5x861.tested0
#print axioms Pack104.Pattern5x861.tested0
#check Pack104.Pattern5x861.verified
#print axioms Pack104.Pattern5x861.verified
#check Pack104.Pattern5x594.core
#print axioms Pack104.Pattern5x594.core
#check Pack104.Pattern5x594.tested0
#print axioms Pack104.Pattern5x594.tested0
#check Pack104.Pattern5x594.verified
#print axioms Pack104.Pattern5x594.verified
#check Pack104.Pattern5x346.core
#print axioms Pack104.Pattern5x346.core
#check Pack104.Pattern5x346.tested0
#print axioms Pack104.Pattern5x346.tested0
#check Pack104.Pattern5x346.verified
#print axioms Pack104.Pattern5x346.verified
#check Pack104.Pattern5x427.core
#print axioms Pack104.Pattern5x427.core
#check Pack104.Pattern5x427.tested0
#print axioms Pack104.Pattern5x427.tested0
#check Pack104.Pattern5x427.verified
#print axioms Pack104.Pattern5x427.verified
#check Pack104.Pattern5x542.core
#print axioms Pack104.Pattern5x542.core
#check Pack104.Pattern5x542.tested0
#print axioms Pack104.Pattern5x542.tested0
#check Pack104.Pattern5x542.verified
#print axioms Pack104.Pattern5x542.verified
#check Pack104.Pattern5x586.core
#print axioms Pack104.Pattern5x586.core
#check Pack104.Pattern5x586.tested0
#print axioms Pack104.Pattern5x586.tested0
#check Pack104.Pattern5x586.verified
#print axioms Pack104.Pattern5x586.verified
#check Pack104.Pattern5x648.core
#print axioms Pack104.Pattern5x648.core
#check Pack104.Pattern5x648.tested0
#print axioms Pack104.Pattern5x648.tested0
#check Pack104.Pattern5x648.verified
#print axioms Pack104.Pattern5x648.verified
#check Pack104.Pattern5x862.core
#print axioms Pack104.Pattern5x862.core
#check Pack104.Pattern5x862.tested0
#print axioms Pack104.Pattern5x862.tested0
#check Pack104.Pattern5x862.verified
#print axioms Pack104.Pattern5x862.verified
#check Pack104.Pattern5x419.core
#print axioms Pack104.Pattern5x419.core
#check Pack104.Pattern5x419.tested0
#print axioms Pack104.Pattern5x419.tested0
#check Pack104.Pattern5x419.verified
#print axioms Pack104.Pattern5x419.verified
#check Pack104.Pattern5x630.core
#print axioms Pack104.Pattern5x630.core
#check Pack104.Pattern5x630.tested0
#print axioms Pack104.Pattern5x630.tested0
#check Pack104.Pattern5x630.verified
#print axioms Pack104.Pattern5x630.verified
#check Pack104.Pattern5x588.core
#print axioms Pack104.Pattern5x588.core
#check Pack104.Pattern5x588.tested0
#print axioms Pack104.Pattern5x588.tested0
#check Pack104.Pattern5x588.verified
#print axioms Pack104.Pattern5x588.verified
#check Pack104.Pattern5x782.core
#print axioms Pack104.Pattern5x782.core
#check Pack104.Pattern5x782.tested0
#print axioms Pack104.Pattern5x782.tested0
#check Pack104.Pattern5x782.verified
#print axioms Pack104.Pattern5x782.verified
#check Pack104.Pattern5x394.core
#print axioms Pack104.Pattern5x394.core
#check Pack104.Pattern5x394.tested0
#print axioms Pack104.Pattern5x394.tested0
#check Pack104.Pattern5x394.verified
#print axioms Pack104.Pattern5x394.verified
#check Pack104.LedgerB12.proved
#print axioms Pack104.LedgerB12.proved
#check Pack104.LedgerB12.verified
#print axioms Pack104.LedgerB12.verified
#check Pack104.Pattern5x393.core
#print axioms Pack104.Pattern5x393.core
#check Pack104.Pattern5x393.tested0
#print axioms Pack104.Pattern5x393.tested0
#check Pack104.Pattern5x393.verified
#print axioms Pack104.Pattern5x393.verified
#check Pack104.Pattern5x540.core
#print axioms Pack104.Pattern5x540.core
#check Pack104.Pattern5x540.tested0
#print axioms Pack104.Pattern5x540.tested0
#check Pack104.Pattern5x540.verified
#print axioms Pack104.Pattern5x540.verified
#check Pack104.Pattern5x421.core
#print axioms Pack104.Pattern5x421.core
#check Pack104.Pattern5x421.tested0
#print axioms Pack104.Pattern5x421.tested0
#check Pack104.Pattern5x421.verified
#print axioms Pack104.Pattern5x421.verified
#check Pack104.Pattern5x775.core
#print axioms Pack104.Pattern5x775.core
#check Pack104.Pattern5x775.tested0
#print axioms Pack104.Pattern5x775.tested0
#check Pack104.Pattern5x775.verified
#print axioms Pack104.Pattern5x775.verified
#check Pack104.Pattern5x866.core
#print axioms Pack104.Pattern5x866.core
#check Pack104.Pattern5x866.tested0
#print axioms Pack104.Pattern5x866.tested0
#check Pack104.Pattern5x866.verified
#print axioms Pack104.Pattern5x866.verified
#check Pack104.Pattern5x396.core
#print axioms Pack104.Pattern5x396.core
#check Pack104.Pattern5x396.tested0
#print axioms Pack104.Pattern5x396.tested0
#check Pack104.Pattern5x396.verified
#print axioms Pack104.Pattern5x396.verified
#check Pack104.Pattern5x532.core
#print axioms Pack104.Pattern5x532.core
#check Pack104.Pattern5x532.tested0
#print axioms Pack104.Pattern5x532.tested0
#check Pack104.Pattern5x532.verified
#print axioms Pack104.Pattern5x532.verified
#check Pack104.Pattern5x397.core
#print axioms Pack104.Pattern5x397.core
#check Pack104.Pattern5x397.tested0
#print axioms Pack104.Pattern5x397.tested0
#check Pack104.Pattern5x397.verified
#print axioms Pack104.Pattern5x397.verified
#check Pack104.Pattern5x337.core
#print axioms Pack104.Pattern5x337.core
#check Pack104.Pattern5x337.tested0
#print axioms Pack104.Pattern5x337.tested0
#check Pack104.Pattern5x337.verified
#print axioms Pack104.Pattern5x337.verified
#check Pack104.Pattern5x376.core
#print axioms Pack104.Pattern5x376.core
#check Pack104.Pattern5x376.tested0
#print axioms Pack104.Pattern5x376.tested0
#check Pack104.Pattern5x376.verified
#print axioms Pack104.Pattern5x376.verified
#check Pack104.Pattern5x804.core
#print axioms Pack104.Pattern5x804.core
#check Pack104.Pattern5x804.tested0
#print axioms Pack104.Pattern5x804.tested0
#check Pack104.Pattern5x804.verified
#print axioms Pack104.Pattern5x804.verified
#check Pack104.Pattern5x823.core
#print axioms Pack104.Pattern5x823.core
#check Pack104.Pattern5x823.tested0
#print axioms Pack104.Pattern5x823.tested0
#check Pack104.Pattern5x823.verified
#print axioms Pack104.Pattern5x823.verified
#check Pack104.Pattern5x378.core
#print axioms Pack104.Pattern5x378.core
#check Pack104.Pattern5x378.tested0
#print axioms Pack104.Pattern5x378.tested0
#check Pack104.Pattern5x378.verified
#print axioms Pack104.Pattern5x378.verified
#check Pack104.Pattern5x381.core
#print axioms Pack104.Pattern5x381.core
#check Pack104.Pattern5x381.tested0
#print axioms Pack104.Pattern5x381.tested0
#check Pack104.Pattern5x381.verified
#print axioms Pack104.Pattern5x381.verified
#check Pack104.Pattern5x609.core
#print axioms Pack104.Pattern5x609.core
#check Pack104.Pattern5x609.tested0
#print axioms Pack104.Pattern5x609.tested0
#check Pack104.Pattern5x609.verified
#print axioms Pack104.Pattern5x609.verified
#check Pack104.Pattern5x366.core
#print axioms Pack104.Pattern5x366.core
#check Pack104.Pattern5x366.tested0
#print axioms Pack104.Pattern5x366.tested0
#check Pack104.Pattern5x366.verified
#print axioms Pack104.Pattern5x366.verified
#check Pack104.Pattern5x359.core
#print axioms Pack104.Pattern5x359.core
#check Pack104.Pattern5x359.tested0
#print axioms Pack104.Pattern5x359.tested0
#check Pack104.Pattern5x359.verified
#print axioms Pack104.Pattern5x359.verified
#check Pack104.Pattern5x787.core
#print axioms Pack104.Pattern5x787.core
#check Pack104.Pattern5x787.tested0
#print axioms Pack104.Pattern5x787.tested0
#check Pack104.Pattern5x787.verified
#print axioms Pack104.Pattern5x787.verified
#check Pack104.Pattern5x543.core
#print axioms Pack104.Pattern5x543.core
#check Pack104.Pattern5x543.tested0
#print axioms Pack104.Pattern5x543.tested0
#check Pack104.Pattern5x543.verified
#print axioms Pack104.Pattern5x543.verified
#check Pack104.Pattern5x645.core
#print axioms Pack104.Pattern5x645.core
#check Pack104.Pattern5x645.tested0
#print axioms Pack104.Pattern5x645.tested0
#check Pack104.Pattern5x645.verified
#print axioms Pack104.Pattern5x645.verified
#check Pack104.Pattern5x432.core
#print axioms Pack104.Pattern5x432.core
#check Pack104.Pattern5x432.tested0
#print axioms Pack104.Pattern5x432.tested0
#check Pack104.Pattern5x432.verified
#print axioms Pack104.Pattern5x432.verified
#check Pack104.Pattern5x520.core
#print axioms Pack104.Pattern5x520.core
#check Pack104.Pattern5x520.tested0
#print axioms Pack104.Pattern5x520.tested0
#check Pack104.Pattern5x520.verified
#print axioms Pack104.Pattern5x520.verified
#check Pack104.LedgerB13.proved
#print axioms Pack104.LedgerB13.proved
#check Pack104.LedgerB13.verified
#print axioms Pack104.LedgerB13.verified
#check Pack104.Pattern5x895.core
#print axioms Pack104.Pattern5x895.core
#check Pack104.Pattern5x895.tested0
#print axioms Pack104.Pattern5x895.tested0
#check Pack104.Pattern5x895.verified
#print axioms Pack104.Pattern5x895.verified
#check Pack104.Pattern5x799.core
#print axioms Pack104.Pattern5x799.core
#check Pack104.Pattern5x799.tested0
#print axioms Pack104.Pattern5x799.tested0
#check Pack104.Pattern5x799.verified
#print axioms Pack104.Pattern5x799.verified
#check Pack104.Pattern5x438.core
#print axioms Pack104.Pattern5x438.core
#check Pack104.Pattern5x438.tested0
#print axioms Pack104.Pattern5x438.tested0
#check Pack104.Pattern5x438.verified
#print axioms Pack104.Pattern5x438.verified
#check Pack104.Pattern5x600.core
#print axioms Pack104.Pattern5x600.core
#check Pack104.Pattern5x600.tested0
#print axioms Pack104.Pattern5x600.tested0
#check Pack104.Pattern5x600.verified
#print axioms Pack104.Pattern5x600.verified
#check Pack104.Pattern5x807.core
#print axioms Pack104.Pattern5x807.core
#check Pack104.Pattern5x807.tested0
#print axioms Pack104.Pattern5x807.tested0
#check Pack104.Pattern5x807.verified
#print axioms Pack104.Pattern5x807.verified
#check Pack104.Pattern5x564.core
#print axioms Pack104.Pattern5x564.core
#check Pack104.Pattern5x564.tested0
#print axioms Pack104.Pattern5x564.tested0
#check Pack104.Pattern5x564.verified
#print axioms Pack104.Pattern5x564.verified
#check Pack104.Pattern5x450.core
#print axioms Pack104.Pattern5x450.core
#check Pack104.Pattern5x450.tested0
#print axioms Pack104.Pattern5x450.tested0
#check Pack104.Pattern5x450.verified
#print axioms Pack104.Pattern5x450.verified
#check Pack104.Pattern5x602.core
#print axioms Pack104.Pattern5x602.core
#check Pack104.Pattern5x602.tested0
#print axioms Pack104.Pattern5x602.tested0
#check Pack104.Pattern5x602.verified
#print axioms Pack104.Pattern5x602.verified
#check Pack104.Pattern5x793.core
#print axioms Pack104.Pattern5x793.core
#check Pack104.Pattern5x793.tested0
#print axioms Pack104.Pattern5x793.tested0
#check Pack104.Pattern5x793.verified
#print axioms Pack104.Pattern5x793.verified
#check Pack104.Pattern5x425.core
#print axioms Pack104.Pattern5x425.core
#check Pack104.Pattern5x425.tested0
#print axioms Pack104.Pattern5x425.tested0
#check Pack104.Pattern5x425.verified
#print axioms Pack104.Pattern5x425.verified
#check Pack104.Pattern5x447.core
#print axioms Pack104.Pattern5x447.core
#check Pack104.Pattern5x447.tested0
#print axioms Pack104.Pattern5x447.tested0
#check Pack104.Pattern5x447.verified
#print axioms Pack104.Pattern5x447.verified
#check Pack104.Pattern5x352.core
#print axioms Pack104.Pattern5x352.core
#check Pack104.Pattern5x352.tested0
#print axioms Pack104.Pattern5x352.tested0
#check Pack104.Pattern5x352.verified
#print axioms Pack104.Pattern5x352.verified
#check Pack104.Pattern5x544.core
#print axioms Pack104.Pattern5x544.core
#check Pack104.Pattern5x544.tested0
#print axioms Pack104.Pattern5x544.tested0
#check Pack104.Pattern5x544.verified
#print axioms Pack104.Pattern5x544.verified
#check Pack104.Pattern5x533.core
#print axioms Pack104.Pattern5x533.core
#check Pack104.Pattern5x533.tested0
#print axioms Pack104.Pattern5x533.tested0
#check Pack104.Pattern5x533.verified
#print axioms Pack104.Pattern5x533.verified
#check Pack104.Pattern5x525.core
#print axioms Pack104.Pattern5x525.core
#check Pack104.Pattern5x525.tested0
#print axioms Pack104.Pattern5x525.tested0
#check Pack104.Pattern5x525.verified
#print axioms Pack104.Pattern5x525.verified
#check Pack104.Pattern5x351.core
#print axioms Pack104.Pattern5x351.core
#check Pack104.Pattern5x351.tested0
#print axioms Pack104.Pattern5x351.tested0
#check Pack104.Pattern5x351.verified
#print axioms Pack104.Pattern5x351.verified
#check Pack104.Pattern5x874.core
#print axioms Pack104.Pattern5x874.core
#check Pack104.Pattern5x874.tested0
#print axioms Pack104.Pattern5x874.tested0
#check Pack104.Pattern5x874.verified
#print axioms Pack104.Pattern5x874.verified
#check Pack104.Pattern5x847.core
#print axioms Pack104.Pattern5x847.core
#check Pack104.Pattern5x847.tested0
#print axioms Pack104.Pattern5x847.tested0
#check Pack104.Pattern5x847.verified
#print axioms Pack104.Pattern5x847.verified
#check Pack104.Pattern5x361.core
#print axioms Pack104.Pattern5x361.core
#check Pack104.Pattern5x361.tested0
#print axioms Pack104.Pattern5x361.tested0
#check Pack104.Pattern5x361.verified
#print axioms Pack104.Pattern5x361.verified
#check Pack104.Pattern5x423.core
#print axioms Pack104.Pattern5x423.core
#check Pack104.Pattern5x423.tested0
#print axioms Pack104.Pattern5x423.tested0
#check Pack104.Pattern5x423.verified
#print axioms Pack104.Pattern5x423.verified
#check Pack104.Pattern5x788.core
#print axioms Pack104.Pattern5x788.core
#check Pack104.Pattern5x788.tested0
#print axioms Pack104.Pattern5x788.tested0
#check Pack104.Pattern5x788.verified
#print axioms Pack104.Pattern5x788.verified
#check Pack104.Pattern5x403.core
#print axioms Pack104.Pattern5x403.core
#check Pack104.Pattern5x403.tested0
#print axioms Pack104.Pattern5x403.tested0
#check Pack104.Pattern5x403.verified
#print axioms Pack104.Pattern5x403.verified
#check Pack104.LedgerB14.proved
#print axioms Pack104.LedgerB14.proved
#check Pack104.LedgerB14.verified
#print axioms Pack104.LedgerB14.verified
#check Pack104.Pattern5x783.core
#print axioms Pack104.Pattern5x783.core
#check Pack104.Pattern5x783.tested0
#print axioms Pack104.Pattern5x783.tested0
#check Pack104.Pattern5x783.verified
#print axioms Pack104.Pattern5x783.verified
#check Pack104.Pattern5x573.core
#print axioms Pack104.Pattern5x573.core
#check Pack104.Pattern5x573.tested0
#print axioms Pack104.Pattern5x573.tested0
#check Pack104.Pattern5x573.verified
#print axioms Pack104.Pattern5x573.verified
#check Pack104.Pattern5x390.core
#print axioms Pack104.Pattern5x390.core
#check Pack104.Pattern5x390.tested0
#print axioms Pack104.Pattern5x390.tested0
#check Pack104.Pattern5x390.verified
#print axioms Pack104.Pattern5x390.verified
#check Pack104.Pattern5x348.core
#print axioms Pack104.Pattern5x348.core
#check Pack104.Pattern5x348.tested0
#print axioms Pack104.Pattern5x348.tested0
#check Pack104.Pattern5x348.verified
#print axioms Pack104.Pattern5x348.verified
#check Pack104.Pattern5x414.core
#print axioms Pack104.Pattern5x414.core
#check Pack104.Pattern5x414.tested0
#print axioms Pack104.Pattern5x414.tested0
#check Pack104.Pattern5x414.verified
#print axioms Pack104.Pattern5x414.verified
#check Pack104.Pattern5x388.core
#print axioms Pack104.Pattern5x388.core
#check Pack104.Pattern5x388.tested0
#print axioms Pack104.Pattern5x388.tested0
#check Pack104.Pattern5x388.verified
#print axioms Pack104.Pattern5x388.verified
#check Pack104.Pattern5x410.core
#print axioms Pack104.Pattern5x410.core
#check Pack104.Pattern5x410.tested0
#print axioms Pack104.Pattern5x410.tested0
#check Pack104.Pattern5x410.verified
#print axioms Pack104.Pattern5x410.verified
#check Pack104.LedgerB15.proved
#print axioms Pack104.LedgerB15.proved
#check Pack104.LedgerB15.verified
#print axioms Pack104.LedgerB15.verified
#check Pack104.FiveSeven.verified
#print axioms Pack104.FiveSeven.verified
#check Pack104.FiveSeven.size
#print axioms Pack104.FiveSeven.size
#check Pack104.FiveSeven.distinct
#print axioms Pack104.FiveSeven.distinct
#check Pack104.Pattern5x085.core
#print axioms Pack104.Pattern5x085.core
#check Pack104.Pattern5x085.tested0
#print axioms Pack104.Pattern5x085.tested0
#check Pack104.Pattern5x085.verified
#print axioms Pack104.Pattern5x085.verified
#check Pack104.Pattern5x062.core
#print axioms Pack104.Pattern5x062.core
#check Pack104.Pattern5x062.tested0
#print axioms Pack104.Pattern5x062.tested0
#check Pack104.Pattern5x062.verified
#print axioms Pack104.Pattern5x062.verified
#check Pack104.Pattern5x735.core
#print axioms Pack104.Pattern5x735.core
#check Pack104.Pattern5x735.tested0
#print axioms Pack104.Pattern5x735.tested0
#check Pack104.Pattern5x735.verified
#print axioms Pack104.Pattern5x735.verified
#check Pack104.Pattern5x056.core
#print axioms Pack104.Pattern5x056.core
#check Pack104.Pattern5x056.tested0
#print axioms Pack104.Pattern5x056.tested0
#check Pack104.Pattern5x056.tested1
#print axioms Pack104.Pattern5x056.tested1
#check Pack104.Pattern5x056.verified
#print axioms Pack104.Pattern5x056.verified
#check Pack104.Pattern5x075.core
#print axioms Pack104.Pattern5x075.core
#check Pack104.Pattern5x075.tested0
#print axioms Pack104.Pattern5x075.tested0
#check Pack104.Pattern5x075.tested1
#print axioms Pack104.Pattern5x075.tested1
#check Pack104.Pattern5x075.verified
#print axioms Pack104.Pattern5x075.verified
#check Pack104.Pattern5x206.core
#print axioms Pack104.Pattern5x206.core
#check Pack104.Pattern5x206.tested0
#print axioms Pack104.Pattern5x206.tested0
#check Pack104.Pattern5x206.verified
#print axioms Pack104.Pattern5x206.verified
#check Pack104.Pattern5x070.core
#print axioms Pack104.Pattern5x070.core
#check Pack104.Pattern5x070.tested0
#print axioms Pack104.Pattern5x070.tested0
#check Pack104.Pattern5x070.tested1
#print axioms Pack104.Pattern5x070.tested1
#check Pack104.Pattern5x070.verified
#print axioms Pack104.Pattern5x070.verified
#check Pack104.Pattern5x165.core
#print axioms Pack104.Pattern5x165.core
#check Pack104.Pattern5x165.tested0
#print axioms Pack104.Pattern5x165.tested0
#check Pack104.Pattern5x165.tested1
#print axioms Pack104.Pattern5x165.tested1
#check Pack104.Pattern5x165.verified
#print axioms Pack104.Pattern5x165.verified
#check Pack104.Pattern5x166.core
#print axioms Pack104.Pattern5x166.core
#check Pack104.Pattern5x166.tested0
#print axioms Pack104.Pattern5x166.tested0
#check Pack104.Pattern5x166.tested1
#print axioms Pack104.Pattern5x166.tested1
#check Pack104.Pattern5x166.verified
#print axioms Pack104.Pattern5x166.verified
#check Pack104.Pattern5x142.core
#print axioms Pack104.Pattern5x142.core
#check Pack104.Pattern5x142.tested0
#print axioms Pack104.Pattern5x142.tested0
#check Pack104.Pattern5x142.tested1
#print axioms Pack104.Pattern5x142.tested1
#check Pack104.Pattern5x142.verified
#print axioms Pack104.Pattern5x142.verified
#check Pack104.Pattern5x742.core
#print axioms Pack104.Pattern5x742.core
#check Pack104.Pattern5x742.tested0
#print axioms Pack104.Pattern5x742.tested0
#check Pack104.Pattern5x742.verified
#print axioms Pack104.Pattern5x742.verified
#check Pack104.Pattern5x495.core
#print axioms Pack104.Pattern5x495.core
#check Pack104.Pattern5x495.tested0
#print axioms Pack104.Pattern5x495.tested0
#check Pack104.Pattern5x495.verified
#print axioms Pack104.Pattern5x495.verified
#check Pack104.Pattern5x037.core
#print axioms Pack104.Pattern5x037.core
#check Pack104.Pattern5x037.tested0
#print axioms Pack104.Pattern5x037.tested0
#check Pack104.Pattern5x037.tested1
#print axioms Pack104.Pattern5x037.tested1
#check Pack104.Pattern5x037.verified
#print axioms Pack104.Pattern5x037.verified
#check Pack104.Pattern5x017.core
#print axioms Pack104.Pattern5x017.core
#check Pack104.Pattern5x017.tested0
#print axioms Pack104.Pattern5x017.tested0
#check Pack104.Pattern5x017.tested1
#print axioms Pack104.Pattern5x017.tested1
#check Pack104.Pattern5x017.verified
#print axioms Pack104.Pattern5x017.verified
#check Pack104.Pattern5x229.core
#print axioms Pack104.Pattern5x229.core
#check Pack104.Pattern5x229.tested0
#print axioms Pack104.Pattern5x229.tested0
#check Pack104.Pattern5x229.verified
#print axioms Pack104.Pattern5x229.verified
#check Pack104.Pattern5x042.core
#print axioms Pack104.Pattern5x042.core
#check Pack104.Pattern5x042.tested0
#print axioms Pack104.Pattern5x042.tested0
#check Pack104.Pattern5x042.tested1
#print axioms Pack104.Pattern5x042.tested1
#check Pack104.Pattern5x042.verified
#print axioms Pack104.Pattern5x042.verified
#check Pack104.Pattern5x038.core
#print axioms Pack104.Pattern5x038.core
#check Pack104.Pattern5x038.tested0
#print axioms Pack104.Pattern5x038.tested0
#check Pack104.Pattern5x038.tested1
#print axioms Pack104.Pattern5x038.tested1
#check Pack104.Pattern5x038.verified
#print axioms Pack104.Pattern5x038.verified
#check Pack104.Pattern5x243.core
#print axioms Pack104.Pattern5x243.core
#check Pack104.Pattern5x243.tested0
#print axioms Pack104.Pattern5x243.tested0
#check Pack104.Pattern5x243.verified
#print axioms Pack104.Pattern5x243.verified
#check Pack104.Pattern5x049.core
#print axioms Pack104.Pattern5x049.core
#check Pack104.Pattern5x049.tested0
#print axioms Pack104.Pattern5x049.tested0
#check Pack104.Pattern5x049.tested1
#print axioms Pack104.Pattern5x049.tested1
#check Pack104.Pattern5x049.verified
#print axioms Pack104.Pattern5x049.verified
#check Pack104.Pattern5x322.core
#print axioms Pack104.Pattern5x322.core
#check Pack104.Pattern5x322.tested0
#print axioms Pack104.Pattern5x322.tested0
#check Pack104.Pattern5x322.verified
#print axioms Pack104.Pattern5x322.verified
#check Pack104.Pattern5x152.core
#print axioms Pack104.Pattern5x152.core
#check Pack104.Pattern5x152.tested0
#print axioms Pack104.Pattern5x152.tested0
#check Pack104.Pattern5x152.tested1
#print axioms Pack104.Pattern5x152.tested1
#check Pack104.Pattern5x152.verified
#print axioms Pack104.Pattern5x152.verified
#check Pack104.Pattern5x104.core
#print axioms Pack104.Pattern5x104.core
#check Pack104.Pattern5x104.tested0
#print axioms Pack104.Pattern5x104.tested0
#check Pack104.Pattern5x104.tested1
#print axioms Pack104.Pattern5x104.tested1
#check Pack104.Pattern5x104.verified
#print axioms Pack104.Pattern5x104.verified
#check Pack104.LedgerC00.proved
#print axioms Pack104.LedgerC00.proved
#check Pack104.LedgerC00.verified
#print axioms Pack104.LedgerC00.verified
#check Pack104.Pattern5x088.core
#print axioms Pack104.Pattern5x088.core
#check Pack104.Pattern5x088.tested0
#print axioms Pack104.Pattern5x088.tested0
#check Pack104.Pattern5x088.tested1
#print axioms Pack104.Pattern5x088.tested1
#check Pack104.Pattern5x088.verified
#print axioms Pack104.Pattern5x088.verified
#check Pack104.Pattern5x120.core
#print axioms Pack104.Pattern5x120.core
#check Pack104.Pattern5x120.tested0
#print axioms Pack104.Pattern5x120.tested0
#check Pack104.Pattern5x120.verified
#print axioms Pack104.Pattern5x120.verified
#check Pack104.Pattern5x151.core
#print axioms Pack104.Pattern5x151.core
#check Pack104.Pattern5x151.tested0
#print axioms Pack104.Pattern5x151.tested0
#check Pack104.Pattern5x151.verified
#print axioms Pack104.Pattern5x151.verified
#check Pack104.Pattern5x191.core
#print axioms Pack104.Pattern5x191.core
#check Pack104.Pattern5x191.tested0
#print axioms Pack104.Pattern5x191.tested0
#check Pack104.Pattern5x191.verified
#print axioms Pack104.Pattern5x191.verified
#check Pack104.Pattern5x326.core
#print axioms Pack104.Pattern5x326.core
#check Pack104.Pattern5x326.tested0
#print axioms Pack104.Pattern5x326.tested0
#check Pack104.Pattern5x326.verified
#print axioms Pack104.Pattern5x326.verified
#check Pack104.Pattern5x116.core
#print axioms Pack104.Pattern5x116.core
#check Pack104.Pattern5x116.tested0
#print axioms Pack104.Pattern5x116.tested0
#check Pack104.Pattern5x116.verified
#print axioms Pack104.Pattern5x116.verified
#check Pack104.Pattern5x295.core
#print axioms Pack104.Pattern5x295.core
#check Pack104.Pattern5x295.tested0
#print axioms Pack104.Pattern5x295.tested0
#check Pack104.Pattern5x295.verified
#print axioms Pack104.Pattern5x295.verified
#check Pack104.Pattern5x097.core
#print axioms Pack104.Pattern5x097.core
#check Pack104.Pattern5x097.tested0
#print axioms Pack104.Pattern5x097.tested0
#check Pack104.Pattern5x097.tested1
#print axioms Pack104.Pattern5x097.tested1
#check Pack104.Pattern5x097.verified
#print axioms Pack104.Pattern5x097.verified
#check Pack104.Pattern5x746.core
#print axioms Pack104.Pattern5x746.core
#check Pack104.Pattern5x746.tested0
#print axioms Pack104.Pattern5x746.tested0
#check Pack104.Pattern5x746.verified
#print axioms Pack104.Pattern5x746.verified
#check Pack104.Pattern5x216.core
#print axioms Pack104.Pattern5x216.core
#check Pack104.Pattern5x216.tested0
#print axioms Pack104.Pattern5x216.tested0
#check Pack104.Pattern5x216.verified
#print axioms Pack104.Pattern5x216.verified
#check Pack104.Pattern5x138.core
#print axioms Pack104.Pattern5x138.core
#check Pack104.Pattern5x138.tested0
#print axioms Pack104.Pattern5x138.tested0
#check Pack104.Pattern5x138.tested1
#print axioms Pack104.Pattern5x138.tested1
#check Pack104.Pattern5x138.verified
#print axioms Pack104.Pattern5x138.verified
#check Pack104.Pattern5x177.core
#print axioms Pack104.Pattern5x177.core
#check Pack104.Pattern5x177.tested0
#print axioms Pack104.Pattern5x177.tested0
#check Pack104.Pattern5x177.tested1
#print axioms Pack104.Pattern5x177.tested1
#check Pack104.Pattern5x177.verified
#print axioms Pack104.Pattern5x177.verified
#check Pack104.Pattern5x014.core
#print axioms Pack104.Pattern5x014.core
#check Pack104.Pattern5x014.tested0
#print axioms Pack104.Pattern5x014.tested0
#check Pack104.Pattern5x014.tested1
#print axioms Pack104.Pattern5x014.tested1
#check Pack104.Pattern5x014.verified
#print axioms Pack104.Pattern5x014.verified
#check Pack104.Pattern5x000.core
#print axioms Pack104.Pattern5x000.core
#check Pack104.Pattern5x000.tested0
#print axioms Pack104.Pattern5x000.tested0
#check Pack104.Pattern5x000.tested1
#print axioms Pack104.Pattern5x000.tested1
#check Pack104.Pattern5x000.verified
#print axioms Pack104.Pattern5x000.verified
#check Pack104.Pattern5x052.core
#print axioms Pack104.Pattern5x052.core
#check Pack104.Pattern5x052.tested0
#print axioms Pack104.Pattern5x052.tested0
#check Pack104.Pattern5x052.verified
#print axioms Pack104.Pattern5x052.verified
#check Pack104.Pattern5x040.core
#print axioms Pack104.Pattern5x040.core
#check Pack104.Pattern5x040.tested0
#print axioms Pack104.Pattern5x040.tested0
#check Pack104.Pattern5x040.tested1
#print axioms Pack104.Pattern5x040.tested1
#check Pack104.Pattern5x040.verified
#print axioms Pack104.Pattern5x040.verified
#check Pack104.Pattern5x051.core
#print axioms Pack104.Pattern5x051.core
#check Pack104.Pattern5x051.tested0
#print axioms Pack104.Pattern5x051.tested0
#check Pack104.Pattern5x051.tested1
#print axioms Pack104.Pattern5x051.tested1
#check Pack104.Pattern5x051.verified
#print axioms Pack104.Pattern5x051.verified
#check Pack104.Pattern5x274.core
#print axioms Pack104.Pattern5x274.core
#check Pack104.Pattern5x274.tested0
#print axioms Pack104.Pattern5x274.tested0
#check Pack104.Pattern5x274.verified
#print axioms Pack104.Pattern5x274.verified
#check Pack104.Pattern5x469.core
#print axioms Pack104.Pattern5x469.core
#check Pack104.Pattern5x469.tested0
#print axioms Pack104.Pattern5x469.tested0
#check Pack104.Pattern5x469.verified
#print axioms Pack104.Pattern5x469.verified
#check Pack104.Pattern5x197.core
#print axioms Pack104.Pattern5x197.core
#check Pack104.Pattern5x197.tested0
#print axioms Pack104.Pattern5x197.tested0
#check Pack104.Pattern5x197.verified
#print axioms Pack104.Pattern5x197.verified
#check Pack104.Pattern5x128.core
#print axioms Pack104.Pattern5x128.core
#check Pack104.Pattern5x128.tested0
#print axioms Pack104.Pattern5x128.tested0
#check Pack104.Pattern5x128.tested1
#print axioms Pack104.Pattern5x128.tested1
#check Pack104.Pattern5x128.verified
#print axioms Pack104.Pattern5x128.verified
#check Pack104.Pattern5x023.core
#print axioms Pack104.Pattern5x023.core
#check Pack104.Pattern5x023.tested0
#print axioms Pack104.Pattern5x023.tested0
#check Pack104.Pattern5x023.tested1
#print axioms Pack104.Pattern5x023.tested1
#check Pack104.Pattern5x023.verified
#print axioms Pack104.Pattern5x023.verified
#check Pack104.LedgerC01.proved
#print axioms Pack104.LedgerC01.proved
#check Pack104.LedgerC01.verified
#print axioms Pack104.LedgerC01.verified
#check Pack104.Pattern5x078.core
#print axioms Pack104.Pattern5x078.core
#check Pack104.Pattern5x078.tested0
#print axioms Pack104.Pattern5x078.tested0
#check Pack104.Pattern5x078.tested1
#print axioms Pack104.Pattern5x078.tested1
#check Pack104.Pattern5x078.verified
#print axioms Pack104.Pattern5x078.verified
#check Pack104.Pattern5x487.core
#print axioms Pack104.Pattern5x487.core
#check Pack104.Pattern5x487.tested0
#print axioms Pack104.Pattern5x487.tested0
#check Pack104.Pattern5x487.verified
#print axioms Pack104.Pattern5x487.verified
#check Pack104.Pattern5x154.core
#print axioms Pack104.Pattern5x154.core
#check Pack104.Pattern5x154.tested0
#print axioms Pack104.Pattern5x154.tested0
#check Pack104.Pattern5x154.verified
#print axioms Pack104.Pattern5x154.verified
#check Pack104.Pattern5x048.core
#print axioms Pack104.Pattern5x048.core
#check Pack104.Pattern5x048.tested0
#print axioms Pack104.Pattern5x048.tested0
#check Pack104.Pattern5x048.tested1
#print axioms Pack104.Pattern5x048.tested1
#check Pack104.Pattern5x048.verified
#print axioms Pack104.Pattern5x048.verified
#check Pack104.Pattern5x331.core
#print axioms Pack104.Pattern5x331.core
#check Pack104.Pattern5x331.tested0
#print axioms Pack104.Pattern5x331.tested0
#check Pack104.Pattern5x331.verified
#print axioms Pack104.Pattern5x331.verified
#check Pack104.Pattern5x148.core
#print axioms Pack104.Pattern5x148.core
#check Pack104.Pattern5x148.tested0
#print axioms Pack104.Pattern5x148.tested0
#check Pack104.Pattern5x148.tested1
#print axioms Pack104.Pattern5x148.tested1
#check Pack104.Pattern5x148.verified
#print axioms Pack104.Pattern5x148.verified
#check Pack104.Pattern5x679.core
#print axioms Pack104.Pattern5x679.core
#check Pack104.Pattern5x679.tested0
#print axioms Pack104.Pattern5x679.tested0
#check Pack104.Pattern5x679.verified
#print axioms Pack104.Pattern5x679.verified
#check Pack104.Pattern5x199.core
#print axioms Pack104.Pattern5x199.core
#check Pack104.Pattern5x199.tested0
#print axioms Pack104.Pattern5x199.tested0
#check Pack104.Pattern5x199.verified
#print axioms Pack104.Pattern5x199.verified
#check Pack104.Pattern5x161.core
#print axioms Pack104.Pattern5x161.core
#check Pack104.Pattern5x161.tested0
#print axioms Pack104.Pattern5x161.tested0
#check Pack104.Pattern5x161.verified
#print axioms Pack104.Pattern5x161.verified
#check Pack104.Pattern5x107.core
#print axioms Pack104.Pattern5x107.core
#check Pack104.Pattern5x107.tested0
#print axioms Pack104.Pattern5x107.tested0
#check Pack104.Pattern5x107.tested1
#print axioms Pack104.Pattern5x107.tested1
#check Pack104.Pattern5x107.verified
#print axioms Pack104.Pattern5x107.verified
#check Pack104.Pattern5x269.core
#print axioms Pack104.Pattern5x269.core
#check Pack104.Pattern5x269.tested0
#print axioms Pack104.Pattern5x269.tested0
#check Pack104.Pattern5x269.verified
#print axioms Pack104.Pattern5x269.verified
#check Pack104.Pattern5x275.core
#print axioms Pack104.Pattern5x275.core
#check Pack104.Pattern5x275.tested0
#print axioms Pack104.Pattern5x275.tested0
#check Pack104.Pattern5x275.verified
#print axioms Pack104.Pattern5x275.verified
#check Pack104.Pattern5x225.core
#print axioms Pack104.Pattern5x225.core
#check Pack104.Pattern5x225.tested0
#print axioms Pack104.Pattern5x225.tested0
#check Pack104.Pattern5x225.verified
#print axioms Pack104.Pattern5x225.verified
#check Pack104.Pattern5x071.core
#print axioms Pack104.Pattern5x071.core
#check Pack104.Pattern5x071.tested0
#print axioms Pack104.Pattern5x071.tested0
#check Pack104.Pattern5x071.tested1
#print axioms Pack104.Pattern5x071.tested1
#check Pack104.Pattern5x071.verified
#print axioms Pack104.Pattern5x071.verified
#check Pack104.Pattern5x315.core
#print axioms Pack104.Pattern5x315.core
#check Pack104.Pattern5x315.tested0
#print axioms Pack104.Pattern5x315.tested0
#check Pack104.Pattern5x315.verified
#print axioms Pack104.Pattern5x315.verified
#check Pack104.Pattern5x483.core
#print axioms Pack104.Pattern5x483.core
#check Pack104.Pattern5x483.tested0
#print axioms Pack104.Pattern5x483.tested0
#check Pack104.Pattern5x483.verified
#print axioms Pack104.Pattern5x483.verified
#check Pack104.Pattern5x499.core
#print axioms Pack104.Pattern5x499.core
#check Pack104.Pattern5x499.tested0
#print axioms Pack104.Pattern5x499.tested0
#check Pack104.Pattern5x499.verified
#print axioms Pack104.Pattern5x499.verified
#check Pack104.Pattern5x297.core
#print axioms Pack104.Pattern5x297.core
#check Pack104.Pattern5x297.tested0
#print axioms Pack104.Pattern5x297.tested0
#check Pack104.Pattern5x297.verified
#print axioms Pack104.Pattern5x297.verified
#check Pack104.Pattern5x303.core
#print axioms Pack104.Pattern5x303.core
#check Pack104.Pattern5x303.tested0
#print axioms Pack104.Pattern5x303.tested0
#check Pack104.Pattern5x303.verified
#print axioms Pack104.Pattern5x303.verified
#check Pack104.Pattern5x092.core
#print axioms Pack104.Pattern5x092.core
#check Pack104.Pattern5x092.tested0
#print axioms Pack104.Pattern5x092.tested0
#check Pack104.Pattern5x092.verified
#print axioms Pack104.Pattern5x092.verified
#check Pack104.Pattern5x237.core
#print axioms Pack104.Pattern5x237.core
#check Pack104.Pattern5x237.tested0
#print axioms Pack104.Pattern5x237.tested0
#check Pack104.Pattern5x237.verified
#print axioms Pack104.Pattern5x237.verified
#check Pack104.Pattern5x321.core
#print axioms Pack104.Pattern5x321.core
#check Pack104.Pattern5x321.tested0
#print axioms Pack104.Pattern5x321.tested0
#check Pack104.Pattern5x321.verified
#print axioms Pack104.Pattern5x321.verified
#check Pack104.LedgerC02.proved
#print axioms Pack104.LedgerC02.proved
#check Pack104.LedgerC02.verified
#print axioms Pack104.LedgerC02.verified
#check Pack104.Pattern5x170.core
#print axioms Pack104.Pattern5x170.core
#check Pack104.Pattern5x170.tested0
#print axioms Pack104.Pattern5x170.tested0
#check Pack104.Pattern5x170.verified
#print axioms Pack104.Pattern5x170.verified
#check Pack104.Pattern5x309.core
#print axioms Pack104.Pattern5x309.core
#check Pack104.Pattern5x309.tested0
#print axioms Pack104.Pattern5x309.tested0
#check Pack104.Pattern5x309.verified
#print axioms Pack104.Pattern5x309.verified
#check Pack104.Pattern5x009.core
#print axioms Pack104.Pattern5x009.core
#check Pack104.Pattern5x009.tested0
#print axioms Pack104.Pattern5x009.tested0
#check Pack104.Pattern5x009.tested1
#print axioms Pack104.Pattern5x009.tested1
#check Pack104.Pattern5x009.verified
#print axioms Pack104.Pattern5x009.verified
#check Pack104.Pattern5x035.core
#print axioms Pack104.Pattern5x035.core
#check Pack104.Pattern5x035.tested0
#print axioms Pack104.Pattern5x035.tested0
#check Pack104.Pattern5x035.tested1
#print axioms Pack104.Pattern5x035.tested1
#check Pack104.Pattern5x035.verified
#print axioms Pack104.Pattern5x035.verified
#check Pack104.Pattern5x022.core
#print axioms Pack104.Pattern5x022.core
#check Pack104.Pattern5x022.tested0
#print axioms Pack104.Pattern5x022.tested0
#check Pack104.Pattern5x022.tested1
#print axioms Pack104.Pattern5x022.tested1
#check Pack104.Pattern5x022.verified
#print axioms Pack104.Pattern5x022.verified
#check Pack104.Pattern5x494.core
#print axioms Pack104.Pattern5x494.core
#check Pack104.Pattern5x494.tested0
#print axioms Pack104.Pattern5x494.tested0
#check Pack104.Pattern5x494.verified
#print axioms Pack104.Pattern5x494.verified
#check Pack104.Pattern5x235.core
#print axioms Pack104.Pattern5x235.core
#check Pack104.Pattern5x235.tested0
#print axioms Pack104.Pattern5x235.tested0
#check Pack104.Pattern5x235.verified
#print axioms Pack104.Pattern5x235.verified
#check Pack104.Pattern5x268.core
#print axioms Pack104.Pattern5x268.core
#check Pack104.Pattern5x268.tested0
#print axioms Pack104.Pattern5x268.tested0
#check Pack104.Pattern5x268.verified
#print axioms Pack104.Pattern5x268.verified
#check Pack104.Pattern5x238.core
#print axioms Pack104.Pattern5x238.core
#check Pack104.Pattern5x238.tested0
#print axioms Pack104.Pattern5x238.tested0
#check Pack104.Pattern5x238.verified
#print axioms Pack104.Pattern5x238.verified
#check Pack104.Pattern5x089.core
#print axioms Pack104.Pattern5x089.core
#check Pack104.Pattern5x089.tested0
#print axioms Pack104.Pattern5x089.tested0
#check Pack104.Pattern5x089.tested1
#print axioms Pack104.Pattern5x089.tested1
#check Pack104.Pattern5x089.verified
#print axioms Pack104.Pattern5x089.verified
#check Pack104.Pattern5x100.core
#print axioms Pack104.Pattern5x100.core
#check Pack104.Pattern5x100.tested0
#print axioms Pack104.Pattern5x100.tested0
#check Pack104.Pattern5x100.verified
#print axioms Pack104.Pattern5x100.verified
#check Pack104.Pattern5x036.core
#print axioms Pack104.Pattern5x036.core
#check Pack104.Pattern5x036.tested0
#print axioms Pack104.Pattern5x036.tested0
#check Pack104.Pattern5x036.tested1
#print axioms Pack104.Pattern5x036.tested1
#check Pack104.Pattern5x036.verified
#print axioms Pack104.Pattern5x036.verified
#check Pack104.Pattern5x106.core
#print axioms Pack104.Pattern5x106.core
#check Pack104.Pattern5x106.tested0
#print axioms Pack104.Pattern5x106.tested0
#check Pack104.Pattern5x106.tested1
#print axioms Pack104.Pattern5x106.tested1
#check Pack104.Pattern5x106.verified
#print axioms Pack104.Pattern5x106.verified
#check Pack104.Pattern5x504.core
#print axioms Pack104.Pattern5x504.core
#check Pack104.Pattern5x504.tested0
#print axioms Pack104.Pattern5x504.tested0
#check Pack104.Pattern5x504.verified
#print axioms Pack104.Pattern5x504.verified
#check Pack104.Pattern5x480.core
#print axioms Pack104.Pattern5x480.core
#check Pack104.Pattern5x480.tested0
#print axioms Pack104.Pattern5x480.tested0
#check Pack104.Pattern5x480.verified
#print axioms Pack104.Pattern5x480.verified
#check Pack104.Pattern5x059.core
#print axioms Pack104.Pattern5x059.core
#check Pack104.Pattern5x059.tested0
#print axioms Pack104.Pattern5x059.tested0
#check Pack104.Pattern5x059.verified
#print axioms Pack104.Pattern5x059.verified
#check Pack104.Pattern5x044.core
#print axioms Pack104.Pattern5x044.core
#check Pack104.Pattern5x044.tested0
#print axioms Pack104.Pattern5x044.tested0
#check Pack104.Pattern5x044.tested1
#print axioms Pack104.Pattern5x044.tested1
#check Pack104.Pattern5x044.verified
#print axioms Pack104.Pattern5x044.verified
#check Pack104.Pattern5x156.core
#print axioms Pack104.Pattern5x156.core
#check Pack104.Pattern5x156.tested0
#print axioms Pack104.Pattern5x156.tested0
#check Pack104.Pattern5x156.tested1
#print axioms Pack104.Pattern5x156.tested1
#check Pack104.Pattern5x156.verified
#print axioms Pack104.Pattern5x156.verified
#check Pack104.Pattern5x130.core
#print axioms Pack104.Pattern5x130.core
#check Pack104.Pattern5x130.tested0
#print axioms Pack104.Pattern5x130.tested0
#check Pack104.Pattern5x130.tested1
#print axioms Pack104.Pattern5x130.tested1
#check Pack104.Pattern5x130.verified
#print axioms Pack104.Pattern5x130.verified
#check Pack104.Pattern5x207.core
#print axioms Pack104.Pattern5x207.core
#check Pack104.Pattern5x207.tested0
#print axioms Pack104.Pattern5x207.tested0
#check Pack104.Pattern5x207.verified
#print axioms Pack104.Pattern5x207.verified
#check Pack104.Pattern5x227.core
#print axioms Pack104.Pattern5x227.core
#check Pack104.Pattern5x227.tested0
#print axioms Pack104.Pattern5x227.tested0
#check Pack104.Pattern5x227.verified
#print axioms Pack104.Pattern5x227.verified
#check Pack104.Pattern5x187.core
#print axioms Pack104.Pattern5x187.core
#check Pack104.Pattern5x187.tested0
#print axioms Pack104.Pattern5x187.tested0
#check Pack104.Pattern5x187.tested1
#print axioms Pack104.Pattern5x187.tested1
#check Pack104.Pattern5x187.verified
#print axioms Pack104.Pattern5x187.verified
#check Pack104.LedgerC03.proved
#print axioms Pack104.LedgerC03.proved
#check Pack104.LedgerC03.verified
#print axioms Pack104.LedgerC03.verified
#check Pack104.Pattern5x080.core
#print axioms Pack104.Pattern5x080.core
#check Pack104.Pattern5x080.tested0
#print axioms Pack104.Pattern5x080.tested0
#check Pack104.Pattern5x080.tested1
#print axioms Pack104.Pattern5x080.tested1
#check Pack104.Pattern5x080.verified
#print axioms Pack104.Pattern5x080.verified
#check Pack104.Pattern5x325.core
#print axioms Pack104.Pattern5x325.core
#check Pack104.Pattern5x325.tested0
#print axioms Pack104.Pattern5x325.tested0
#check Pack104.Pattern5x325.verified
#print axioms Pack104.Pattern5x325.verified
#check Pack104.Pattern5x242.core
#print axioms Pack104.Pattern5x242.core
#check Pack104.Pattern5x242.tested0
#print axioms Pack104.Pattern5x242.tested0
#check Pack104.Pattern5x242.verified
#print axioms Pack104.Pattern5x242.verified
#check Pack104.Pattern5x293.core
#print axioms Pack104.Pattern5x293.core
#check Pack104.Pattern5x293.tested0
#print axioms Pack104.Pattern5x293.tested0
#check Pack104.Pattern5x293.verified
#print axioms Pack104.Pattern5x293.verified
#check Pack104.Pattern5x486.core
#print axioms Pack104.Pattern5x486.core
#check Pack104.Pattern5x486.tested0
#print axioms Pack104.Pattern5x486.tested0
#check Pack104.Pattern5x486.verified
#print axioms Pack104.Pattern5x486.verified
#check Pack104.Pattern5x101.core
#print axioms Pack104.Pattern5x101.core
#check Pack104.Pattern5x101.tested0
#print axioms Pack104.Pattern5x101.tested0
#check Pack104.Pattern5x101.tested1
#print axioms Pack104.Pattern5x101.tested1
#check Pack104.Pattern5x101.verified
#print axioms Pack104.Pattern5x101.verified
#check Pack104.Pattern5x084.core
#print axioms Pack104.Pattern5x084.core
#check Pack104.Pattern5x084.tested0
#print axioms Pack104.Pattern5x084.tested0
#check Pack104.Pattern5x084.tested1
#print axioms Pack104.Pattern5x084.tested1
#check Pack104.Pattern5x084.verified
#print axioms Pack104.Pattern5x084.verified
#check Pack104.Pattern5x033.core
#print axioms Pack104.Pattern5x033.core
#check Pack104.Pattern5x033.tested0
#print axioms Pack104.Pattern5x033.tested0
#check Pack104.Pattern5x033.tested1
#print axioms Pack104.Pattern5x033.tested1
#check Pack104.Pattern5x033.verified
#print axioms Pack104.Pattern5x033.verified
#check Pack104.Pattern5x313.core
#print axioms Pack104.Pattern5x313.core
#check Pack104.Pattern5x313.tested0
#print axioms Pack104.Pattern5x313.tested0
#check Pack104.Pattern5x313.verified
#print axioms Pack104.Pattern5x313.verified
#check Pack104.Pattern5x245.core
#print axioms Pack104.Pattern5x245.core
#check Pack104.Pattern5x245.tested0
#print axioms Pack104.Pattern5x245.tested0
#check Pack104.Pattern5x245.verified
#print axioms Pack104.Pattern5x245.verified
#check Pack104.Pattern5x300.core
#print axioms Pack104.Pattern5x300.core
#check Pack104.Pattern5x300.tested0
#print axioms Pack104.Pattern5x300.tested0
#check Pack104.Pattern5x300.verified
#print axioms Pack104.Pattern5x300.verified
#check Pack104.Pattern5x329.core
#print axioms Pack104.Pattern5x329.core
#check Pack104.Pattern5x329.tested0
#print axioms Pack104.Pattern5x329.tested0
#check Pack104.Pattern5x329.verified
#print axioms Pack104.Pattern5x329.verified
#check Pack104.Pattern5x684.core
#print axioms Pack104.Pattern5x684.core
#check Pack104.Pattern5x684.tested0
#print axioms Pack104.Pattern5x684.tested0
#check Pack104.Pattern5x684.verified
#print axioms Pack104.Pattern5x684.verified
#check Pack104.Pattern5x175.core
#print axioms Pack104.Pattern5x175.core
#check Pack104.Pattern5x175.tested0
#print axioms Pack104.Pattern5x175.tested0
#check Pack104.Pattern5x175.verified
#print axioms Pack104.Pattern5x175.verified
#check Pack104.Pattern5x068.core
#print axioms Pack104.Pattern5x068.core
#check Pack104.Pattern5x068.tested0
#print axioms Pack104.Pattern5x068.tested0
#check Pack104.Pattern5x068.tested1
#print axioms Pack104.Pattern5x068.tested1
#check Pack104.Pattern5x068.verified
#print axioms Pack104.Pattern5x068.verified
#check Pack104.Pattern5x041.core
#print axioms Pack104.Pattern5x041.core
#check Pack104.Pattern5x041.tested0
#print axioms Pack104.Pattern5x041.tested0
#check Pack104.Pattern5x041.tested1
#print axioms Pack104.Pattern5x041.tested1
#check Pack104.Pattern5x041.verified
#print axioms Pack104.Pattern5x041.verified
#check Pack104.Pattern5x463.core
#print axioms Pack104.Pattern5x463.core
#check Pack104.Pattern5x463.tested0
#print axioms Pack104.Pattern5x463.tested0
#check Pack104.Pattern5x463.verified
#print axioms Pack104.Pattern5x463.verified
#check Pack104.Pattern5x122.core
#print axioms Pack104.Pattern5x122.core
#check Pack104.Pattern5x122.tested0
#print axioms Pack104.Pattern5x122.tested0
#check Pack104.Pattern5x122.tested1
#print axioms Pack104.Pattern5x122.tested1
#check Pack104.Pattern5x122.verified
#print axioms Pack104.Pattern5x122.verified
#check Pack104.Pattern5x289.core
#print axioms Pack104.Pattern5x289.core
#check Pack104.Pattern5x289.tested0
#print axioms Pack104.Pattern5x289.tested0
#check Pack104.Pattern5x289.verified
#print axioms Pack104.Pattern5x289.verified
#check Pack104.Pattern5x112.core
#print axioms Pack104.Pattern5x112.core
#check Pack104.Pattern5x112.tested0
#print axioms Pack104.Pattern5x112.tested0
#check Pack104.Pattern5x112.verified
#print axioms Pack104.Pattern5x112.verified
#check Pack104.Pattern5x114.core
#print axioms Pack104.Pattern5x114.core
#check Pack104.Pattern5x114.tested0
#print axioms Pack104.Pattern5x114.tested0
#check Pack104.Pattern5x114.tested1
#print axioms Pack104.Pattern5x114.tested1
#check Pack104.Pattern5x114.verified
#print axioms Pack104.Pattern5x114.verified
#check Pack104.Pattern5x025.core
#print axioms Pack104.Pattern5x025.core
#check Pack104.Pattern5x025.tested0
#print axioms Pack104.Pattern5x025.tested0
#check Pack104.Pattern5x025.tested1
#print axioms Pack104.Pattern5x025.tested1
#check Pack104.Pattern5x025.verified
#print axioms Pack104.Pattern5x025.verified
#check Pack104.LedgerC04.proved
#print axioms Pack104.LedgerC04.proved
#check Pack104.LedgerC04.verified
#print axioms Pack104.LedgerC04.verified
#check Pack104.Pattern5x063.core
#print axioms Pack104.Pattern5x063.core
#check Pack104.Pattern5x063.tested0
#print axioms Pack104.Pattern5x063.tested0
#check Pack104.Pattern5x063.verified
#print axioms Pack104.Pattern5x063.verified
#check Pack104.Pattern5x183.core
#print axioms Pack104.Pattern5x183.core
#check Pack104.Pattern5x183.tested0
#print axioms Pack104.Pattern5x183.tested0
#check Pack104.Pattern5x183.tested1
#print axioms Pack104.Pattern5x183.tested1
#check Pack104.Pattern5x183.verified
#print axioms Pack104.Pattern5x183.verified
#check Pack104.Pattern5x252.core
#print axioms Pack104.Pattern5x252.core
#check Pack104.Pattern5x252.tested0
#print axioms Pack104.Pattern5x252.tested0
#check Pack104.Pattern5x252.verified
#print axioms Pack104.Pattern5x252.verified
#check Pack104.Pattern5x099.core
#print axioms Pack104.Pattern5x099.core
#check Pack104.Pattern5x099.tested0
#print axioms Pack104.Pattern5x099.tested0
#check Pack104.Pattern5x099.tested1
#print axioms Pack104.Pattern5x099.tested1
#check Pack104.Pattern5x099.verified
#print axioms Pack104.Pattern5x099.verified
#check Pack104.Pattern5x205.core
#print axioms Pack104.Pattern5x205.core
#check Pack104.Pattern5x205.tested0
#print axioms Pack104.Pattern5x205.tested0
#check Pack104.Pattern5x205.verified
#print axioms Pack104.Pattern5x205.verified
#check Pack104.Pattern5x050.core
#print axioms Pack104.Pattern5x050.core
#check Pack104.Pattern5x050.tested0
#print axioms Pack104.Pattern5x050.tested0
#check Pack104.Pattern5x050.tested1
#print axioms Pack104.Pattern5x050.tested1
#check Pack104.Pattern5x050.verified
#print axioms Pack104.Pattern5x050.verified
#check Pack104.Pattern5x047.core
#print axioms Pack104.Pattern5x047.core
#check Pack104.Pattern5x047.tested0
#print axioms Pack104.Pattern5x047.tested0
#check Pack104.Pattern5x047.tested1
#print axioms Pack104.Pattern5x047.tested1
#check Pack104.Pattern5x047.verified
#print axioms Pack104.Pattern5x047.verified
#check Pack104.Pattern5x143.core
#print axioms Pack104.Pattern5x143.core
#check Pack104.Pattern5x143.tested0
#print axioms Pack104.Pattern5x143.tested0
#check Pack104.Pattern5x143.tested1
#print axioms Pack104.Pattern5x143.tested1
#check Pack104.Pattern5x143.verified
#print axioms Pack104.Pattern5x143.verified
#check Pack104.Pattern5x195.core
#print axioms Pack104.Pattern5x195.core
#check Pack104.Pattern5x195.tested0
#print axioms Pack104.Pattern5x195.tested0
#check Pack104.Pattern5x195.verified
#print axioms Pack104.Pattern5x195.verified
#check Pack104.Pattern5x026.core
#print axioms Pack104.Pattern5x026.core
#check Pack104.Pattern5x026.tested0
#print axioms Pack104.Pattern5x026.tested0
#check Pack104.Pattern5x026.tested1
#print axioms Pack104.Pattern5x026.tested1
#check Pack104.Pattern5x026.verified
#print axioms Pack104.Pattern5x026.verified
#check Pack104.Pattern5x153.core
#print axioms Pack104.Pattern5x153.core
#check Pack104.Pattern5x153.tested0
#print axioms Pack104.Pattern5x153.tested0
#check Pack104.Pattern5x153.verified
#print axioms Pack104.Pattern5x153.verified
#check Pack104.Pattern5x103.core
#print axioms Pack104.Pattern5x103.core
#check Pack104.Pattern5x103.tested0
#print axioms Pack104.Pattern5x103.tested0
#check Pack104.Pattern5x103.tested1
#print axioms Pack104.Pattern5x103.tested1
#check Pack104.Pattern5x103.verified
#print axioms Pack104.Pattern5x103.verified
#check Pack104.Pattern5x167.core
#print axioms Pack104.Pattern5x167.core
#check Pack104.Pattern5x167.tested0
#print axioms Pack104.Pattern5x167.tested0
#check Pack104.Pattern5x167.verified
#print axioms Pack104.Pattern5x167.verified
#check Pack104.Pattern5x030.core
#print axioms Pack104.Pattern5x030.core
#check Pack104.Pattern5x030.tested0
#print axioms Pack104.Pattern5x030.tested0
#check Pack104.Pattern5x030.verified
#print axioms Pack104.Pattern5x030.verified
#check Pack104.Pattern5x144.core
#print axioms Pack104.Pattern5x144.core
#check Pack104.Pattern5x144.tested0
#print axioms Pack104.Pattern5x144.tested0
#check Pack104.Pattern5x144.tested1
#print axioms Pack104.Pattern5x144.tested1
#check Pack104.Pattern5x144.verified
#print axioms Pack104.Pattern5x144.verified
#check Pack104.Pattern5x039.core
#print axioms Pack104.Pattern5x039.core
#check Pack104.Pattern5x039.tested0
#print axioms Pack104.Pattern5x039.tested0
#check Pack104.Pattern5x039.tested1
#print axioms Pack104.Pattern5x039.tested1
#check Pack104.Pattern5x039.verified
#print axioms Pack104.Pattern5x039.verified
#check Pack104.Pattern5x500.core
#print axioms Pack104.Pattern5x500.core
#check Pack104.Pattern5x500.tested0
#print axioms Pack104.Pattern5x500.tested0
#check Pack104.Pattern5x500.verified
#print axioms Pack104.Pattern5x500.verified
#check Pack104.Pattern5x505.core
#print axioms Pack104.Pattern5x505.core
#check Pack104.Pattern5x505.tested0
#print axioms Pack104.Pattern5x505.tested0
#check Pack104.Pattern5x505.verified
#print axioms Pack104.Pattern5x505.verified
#check Pack104.Pattern5x096.core
#print axioms Pack104.Pattern5x096.core
#check Pack104.Pattern5x096.tested0
#print axioms Pack104.Pattern5x096.tested0
#check Pack104.Pattern5x096.tested1
#print axioms Pack104.Pattern5x096.tested1
#check Pack104.Pattern5x096.verified
#print axioms Pack104.Pattern5x096.verified
#check Pack104.Pattern5x674.core
#print axioms Pack104.Pattern5x674.core
#check Pack104.Pattern5x674.tested0
#print axioms Pack104.Pattern5x674.tested0
#check Pack104.Pattern5x674.verified
#print axioms Pack104.Pattern5x674.verified
#check Pack104.Pattern5x011.core
#print axioms Pack104.Pattern5x011.core
#check Pack104.Pattern5x011.tested0
#print axioms Pack104.Pattern5x011.tested0
#check Pack104.Pattern5x011.tested1
#print axioms Pack104.Pattern5x011.tested1
#check Pack104.Pattern5x011.verified
#print axioms Pack104.Pattern5x011.verified
#check Pack104.Pattern5x240.core
#print axioms Pack104.Pattern5x240.core
#check Pack104.Pattern5x240.tested0
#print axioms Pack104.Pattern5x240.tested0
#check Pack104.Pattern5x240.verified
#print axioms Pack104.Pattern5x240.verified
#check Pack104.LedgerC05.proved
#print axioms Pack104.LedgerC05.proved
#check Pack104.LedgerC05.verified
#print axioms Pack104.LedgerC05.verified
#check Pack104.Pattern5x188.core
#print axioms Pack104.Pattern5x188.core
#check Pack104.Pattern5x188.tested0
#print axioms Pack104.Pattern5x188.tested0
#check Pack104.Pattern5x188.tested1
#print axioms Pack104.Pattern5x188.tested1
#check Pack104.Pattern5x188.verified
#print axioms Pack104.Pattern5x188.verified
#check Pack104.Pattern5x113.core
#print axioms Pack104.Pattern5x113.core
#check Pack104.Pattern5x113.tested0
#print axioms Pack104.Pattern5x113.tested0
#check Pack104.Pattern5x113.verified
#print axioms Pack104.Pattern5x113.verified
#check Pack104.Pattern5x155.core
#print axioms Pack104.Pattern5x155.core
#check Pack104.Pattern5x155.tested0
#print axioms Pack104.Pattern5x155.tested0
#check Pack104.Pattern5x155.verified
#print axioms Pack104.Pattern5x155.verified
#check Pack104.Pattern5x010.core
#print axioms Pack104.Pattern5x010.core
#check Pack104.Pattern5x010.tested0
#print axioms Pack104.Pattern5x010.tested0
#check Pack104.Pattern5x010.tested1
#print axioms Pack104.Pattern5x010.tested1
#check Pack104.Pattern5x010.verified
#print axioms Pack104.Pattern5x010.verified
#check Pack104.Pattern5x021.core
#print axioms Pack104.Pattern5x021.core
#check Pack104.Pattern5x021.tested0
#print axioms Pack104.Pattern5x021.tested0
#check Pack104.Pattern5x021.tested1
#print axioms Pack104.Pattern5x021.tested1
#check Pack104.Pattern5x021.verified
#print axioms Pack104.Pattern5x021.verified
#check Pack104.Pattern5x200.core
#print axioms Pack104.Pattern5x200.core
#check Pack104.Pattern5x200.tested0
#print axioms Pack104.Pattern5x200.tested0
#check Pack104.Pattern5x200.verified
#print axioms Pack104.Pattern5x200.verified
#check Pack104.Pattern5x178.core
#print axioms Pack104.Pattern5x178.core
#check Pack104.Pattern5x178.tested0
#print axioms Pack104.Pattern5x178.tested0
#check Pack104.Pattern5x178.tested1
#print axioms Pack104.Pattern5x178.tested1
#check Pack104.Pattern5x178.verified
#print axioms Pack104.Pattern5x178.verified
#check Pack104.Pattern5x267.core
#print axioms Pack104.Pattern5x267.core
#check Pack104.Pattern5x267.tested0
#print axioms Pack104.Pattern5x267.tested0
#check Pack104.Pattern5x267.verified
#print axioms Pack104.Pattern5x267.verified
#check Pack104.Pattern5x307.core
#print axioms Pack104.Pattern5x307.core
#check Pack104.Pattern5x307.tested0
#print axioms Pack104.Pattern5x307.tested0
#check Pack104.Pattern5x307.verified
#print axioms Pack104.Pattern5x307.verified
#check Pack104.Pattern5x082.core
#print axioms Pack104.Pattern5x082.core
#check Pack104.Pattern5x082.tested0
#print axioms Pack104.Pattern5x082.tested0
#check Pack104.Pattern5x082.tested1
#print axioms Pack104.Pattern5x082.tested1
#check Pack104.Pattern5x082.verified
#print axioms Pack104.Pattern5x082.verified
#check Pack104.Pattern5x475.core
#print axioms Pack104.Pattern5x475.core
#check Pack104.Pattern5x475.tested0
#print axioms Pack104.Pattern5x475.tested0
#check Pack104.Pattern5x475.verified
#print axioms Pack104.Pattern5x475.verified
#check Pack104.Pattern5x149.core
#print axioms Pack104.Pattern5x149.core
#check Pack104.Pattern5x149.tested0
#print axioms Pack104.Pattern5x149.tested0
#check Pack104.Pattern5x149.tested1
#print axioms Pack104.Pattern5x149.tested1
#check Pack104.Pattern5x149.verified
#print axioms Pack104.Pattern5x149.verified
#check Pack104.Pattern5x001.core
#print axioms Pack104.Pattern5x001.core
#check Pack104.Pattern5x001.tested0
#print axioms Pack104.Pattern5x001.tested0
#check Pack104.Pattern5x001.tested1
#print axioms Pack104.Pattern5x001.tested1
#check Pack104.Pattern5x001.verified
#print axioms Pack104.Pattern5x001.verified
#check Pack104.Pattern5x474.core
#print axioms Pack104.Pattern5x474.core
#check Pack104.Pattern5x474.tested0
#print axioms Pack104.Pattern5x474.tested0
#check Pack104.Pattern5x474.verified
#print axioms Pack104.Pattern5x474.verified
#check Pack104.Pattern5x201.core
#print axioms Pack104.Pattern5x201.core
#check Pack104.Pattern5x201.tested0
#print axioms Pack104.Pattern5x201.tested0
#check Pack104.Pattern5x201.verified
#print axioms Pack104.Pattern5x201.verified
#check Pack104.Pattern5x168.core
#print axioms Pack104.Pattern5x168.core
#check Pack104.Pattern5x168.tested0
#print axioms Pack104.Pattern5x168.tested0
#check Pack104.Pattern5x168.verified
#print axioms Pack104.Pattern5x168.verified
#check Pack104.Pattern5x163.core
#print axioms Pack104.Pattern5x163.core
#check Pack104.Pattern5x163.tested0
#print axioms Pack104.Pattern5x163.tested0
#check Pack104.Pattern5x163.tested1
#print axioms Pack104.Pattern5x163.tested1
#check Pack104.Pattern5x163.verified
#print axioms Pack104.Pattern5x163.verified
#check Pack104.Pattern5x110.core
#print axioms Pack104.Pattern5x110.core
#check Pack104.Pattern5x110.tested0
#print axioms Pack104.Pattern5x110.tested0
#check Pack104.Pattern5x110.tested1
#print axioms Pack104.Pattern5x110.tested1
#check Pack104.Pattern5x110.verified
#print axioms Pack104.Pattern5x110.verified
#check Pack104.Pattern5x176.core
#print axioms Pack104.Pattern5x176.core
#check Pack104.Pattern5x176.tested0
#print axioms Pack104.Pattern5x176.tested0
#check Pack104.Pattern5x176.verified
#print axioms Pack104.Pattern5x176.verified
#check Pack104.Pattern5x124.core
#print axioms Pack104.Pattern5x124.core
#check Pack104.Pattern5x124.tested0
#print axioms Pack104.Pattern5x124.tested0
#check Pack104.Pattern5x124.tested1
#print axioms Pack104.Pattern5x124.tested1
#check Pack104.Pattern5x124.verified
#print axioms Pack104.Pattern5x124.verified
#check Pack104.Pattern5x147.core
#print axioms Pack104.Pattern5x147.core
#check Pack104.Pattern5x147.tested0
#print axioms Pack104.Pattern5x147.tested0
#check Pack104.Pattern5x147.verified
#print axioms Pack104.Pattern5x147.verified
#check Pack104.Pattern5x007.core
#print axioms Pack104.Pattern5x007.core
#check Pack104.Pattern5x007.tested0
#print axioms Pack104.Pattern5x007.tested0
#check Pack104.Pattern5x007.tested1
#print axioms Pack104.Pattern5x007.tested1
#check Pack104.Pattern5x007.verified
#print axioms Pack104.Pattern5x007.verified
#check Pack104.LedgerC06.proved
#print axioms Pack104.LedgerC06.proved
#check Pack104.LedgerC06.verified
#print axioms Pack104.LedgerC06.verified
#check Pack104.Pattern5x173.core
#print axioms Pack104.Pattern5x173.core
#check Pack104.Pattern5x173.tested0
#print axioms Pack104.Pattern5x173.tested0
#check Pack104.Pattern5x173.verified
#print axioms Pack104.Pattern5x173.verified
#check Pack104.Pattern5x087.core
#print axioms Pack104.Pattern5x087.core
#check Pack104.Pattern5x087.tested0
#print axioms Pack104.Pattern5x087.tested0
#check Pack104.Pattern5x087.tested1
#print axioms Pack104.Pattern5x087.tested1
#check Pack104.Pattern5x087.verified
#print axioms Pack104.Pattern5x087.verified
#check Pack104.Pattern5x272.core
#print axioms Pack104.Pattern5x272.core
#check Pack104.Pattern5x272.tested0
#print axioms Pack104.Pattern5x272.tested0
#check Pack104.Pattern5x272.verified
#print axioms Pack104.Pattern5x272.verified
#check Pack104.Pattern5x291.core
#print axioms Pack104.Pattern5x291.core
#check Pack104.Pattern5x291.tested0
#print axioms Pack104.Pattern5x291.tested0
#check Pack104.Pattern5x291.verified
#print axioms Pack104.Pattern5x291.verified
#check Pack104.Pattern5x306.core
#print axioms Pack104.Pattern5x306.core
#check Pack104.Pattern5x306.tested0
#print axioms Pack104.Pattern5x306.tested0
#check Pack104.Pattern5x306.verified
#print axioms Pack104.Pattern5x306.verified
#check Pack104.Pattern5x108.core
#print axioms Pack104.Pattern5x108.core
#check Pack104.Pattern5x108.tested0
#print axioms Pack104.Pattern5x108.tested0
#check Pack104.Pattern5x108.tested1
#print axioms Pack104.Pattern5x108.tested1
#check Pack104.Pattern5x108.verified
#print axioms Pack104.Pattern5x108.verified
#check Pack104.Pattern5x133.core
#print axioms Pack104.Pattern5x133.core
#check Pack104.Pattern5x133.tested0
#print axioms Pack104.Pattern5x133.tested0
#check Pack104.Pattern5x133.tested1
#print axioms Pack104.Pattern5x133.tested1
#check Pack104.Pattern5x133.verified
#print axioms Pack104.Pattern5x133.verified
#check Pack104.Pattern5x253.core
#print axioms Pack104.Pattern5x253.core
#check Pack104.Pattern5x253.tested0
#print axioms Pack104.Pattern5x253.tested0
#check Pack104.Pattern5x253.verified
#print axioms Pack104.Pattern5x253.verified
#check Pack104.Pattern5x255.core
#print axioms Pack104.Pattern5x255.core
#check Pack104.Pattern5x255.tested0
#print axioms Pack104.Pattern5x255.tested0
#check Pack104.Pattern5x255.verified
#print axioms Pack104.Pattern5x255.verified
#check Pack104.Pattern5x209.core
#print axioms Pack104.Pattern5x209.core
#check Pack104.Pattern5x209.tested0
#print axioms Pack104.Pattern5x209.tested0
#check Pack104.Pattern5x209.tested1
#print axioms Pack104.Pattern5x209.tested1
#check Pack104.Pattern5x209.verified
#print axioms Pack104.Pattern5x209.verified
#check Pack104.Pattern5x294.core
#print axioms Pack104.Pattern5x294.core
#check Pack104.Pattern5x294.tested0
#print axioms Pack104.Pattern5x294.tested0
#check Pack104.Pattern5x294.verified
#print axioms Pack104.Pattern5x294.verified
#check Pack104.Pattern5x519.core
#print axioms Pack104.Pattern5x519.core
#check Pack104.Pattern5x519.tested0
#print axioms Pack104.Pattern5x519.tested0
#check Pack104.Pattern5x519.verified
#print axioms Pack104.Pattern5x519.verified
#check Pack104.Pattern5x221.core
#print axioms Pack104.Pattern5x221.core
#check Pack104.Pattern5x221.tested0
#print axioms Pack104.Pattern5x221.tested0
#check Pack104.Pattern5x221.verified
#print axioms Pack104.Pattern5x221.verified
#check Pack104.Pattern5x492.core
#print axioms Pack104.Pattern5x492.core
#check Pack104.Pattern5x492.tested0
#print axioms Pack104.Pattern5x492.tested0
#check Pack104.Pattern5x492.verified
#print axioms Pack104.Pattern5x492.verified
#check Pack104.Pattern5x189.core
#print axioms Pack104.Pattern5x189.core
#check Pack104.Pattern5x189.tested0
#print axioms Pack104.Pattern5x189.tested0
#check Pack104.Pattern5x189.verified
#print axioms Pack104.Pattern5x189.verified
#check Pack104.Pattern5x260.core
#print axioms Pack104.Pattern5x260.core
#check Pack104.Pattern5x260.tested0
#print axioms Pack104.Pattern5x260.tested0
#check Pack104.Pattern5x260.verified
#print axioms Pack104.Pattern5x260.verified
#check Pack104.Pattern5x127.core
#print axioms Pack104.Pattern5x127.core
#check Pack104.Pattern5x127.tested0
#print axioms Pack104.Pattern5x127.tested0
#check Pack104.Pattern5x127.tested1
#print axioms Pack104.Pattern5x127.tested1
#check Pack104.Pattern5x127.verified
#print axioms Pack104.Pattern5x127.verified
#check Pack104.Pattern5x517.core
#print axioms Pack104.Pattern5x517.core
#check Pack104.Pattern5x517.tested0
#print axioms Pack104.Pattern5x517.tested0
#check Pack104.Pattern5x517.verified
#print axioms Pack104.Pattern5x517.verified
#check Pack104.Pattern5x473.core
#print axioms Pack104.Pattern5x473.core
#check Pack104.Pattern5x473.tested0
#print axioms Pack104.Pattern5x473.tested0
#check Pack104.Pattern5x473.verified
#print axioms Pack104.Pattern5x473.verified
#check Pack104.Pattern5x069.core
#print axioms Pack104.Pattern5x069.core
#check Pack104.Pattern5x069.tested0
#print axioms Pack104.Pattern5x069.tested0
#check Pack104.Pattern5x069.tested1
#print axioms Pack104.Pattern5x069.tested1
#check Pack104.Pattern5x069.verified
#print axioms Pack104.Pattern5x069.verified
#check Pack104.Pattern5x467.core
#print axioms Pack104.Pattern5x467.core
#check Pack104.Pattern5x467.tested0
#print axioms Pack104.Pattern5x467.tested0
#check Pack104.Pattern5x467.verified
#print axioms Pack104.Pattern5x467.verified
#check Pack104.Pattern5x002.core
#print axioms Pack104.Pattern5x002.core
#check Pack104.Pattern5x002.tested0
#print axioms Pack104.Pattern5x002.tested0
#check Pack104.Pattern5x002.tested1
#print axioms Pack104.Pattern5x002.tested1
#check Pack104.Pattern5x002.verified
#print axioms Pack104.Pattern5x002.verified
#check Pack104.LedgerC07.proved
#print axioms Pack104.LedgerC07.proved
#check Pack104.LedgerC07.verified
#print axioms Pack104.LedgerC07.verified
#check Pack104.Pattern5x282.core
#print axioms Pack104.Pattern5x282.core
#check Pack104.Pattern5x282.tested0
#print axioms Pack104.Pattern5x282.tested0
#check Pack104.Pattern5x282.verified
#print axioms Pack104.Pattern5x282.verified
#check Pack104.Pattern5x072.core
#print axioms Pack104.Pattern5x072.core
#check Pack104.Pattern5x072.tested0
#print axioms Pack104.Pattern5x072.tested0
#check Pack104.Pattern5x072.tested1
#print axioms Pack104.Pattern5x072.tested1
#check Pack104.Pattern5x072.verified
#print axioms Pack104.Pattern5x072.verified
#check Pack104.Pattern5x479.core
#print axioms Pack104.Pattern5x479.core
#check Pack104.Pattern5x479.tested0
#print axioms Pack104.Pattern5x479.tested0
#check Pack104.Pattern5x479.verified
#print axioms Pack104.Pattern5x479.verified
#check Pack104.Pattern5x254.core
#print axioms Pack104.Pattern5x254.core
#check Pack104.Pattern5x254.tested0
#print axioms Pack104.Pattern5x254.tested0
#check Pack104.Pattern5x254.verified
#print axioms Pack104.Pattern5x254.verified
#check Pack104.Pattern5x171.core
#print axioms Pack104.Pattern5x171.core
#check Pack104.Pattern5x171.tested0
#print axioms Pack104.Pattern5x171.tested0
#check Pack104.Pattern5x171.verified
#print axioms Pack104.Pattern5x171.verified
#check Pack104.Pattern5x019.core
#print axioms Pack104.Pattern5x019.core
#check Pack104.Pattern5x019.tested0
#print axioms Pack104.Pattern5x019.tested0
#check Pack104.Pattern5x019.tested1
#print axioms Pack104.Pattern5x019.tested1
#check Pack104.Pattern5x019.verified
#print axioms Pack104.Pattern5x019.verified
#check Pack104.Pattern5x117.core
#print axioms Pack104.Pattern5x117.core
#check Pack104.Pattern5x117.tested0
#print axioms Pack104.Pattern5x117.tested0
#check Pack104.Pattern5x117.tested1
#print axioms Pack104.Pattern5x117.tested1
#check Pack104.Pattern5x117.verified
#print axioms Pack104.Pattern5x117.verified
#check Pack104.Pattern5x005.core
#print axioms Pack104.Pattern5x005.core
#check Pack104.Pattern5x005.tested0
#print axioms Pack104.Pattern5x005.tested0
#check Pack104.Pattern5x005.tested1
#print axioms Pack104.Pattern5x005.tested1
#check Pack104.Pattern5x005.verified
#print axioms Pack104.Pattern5x005.verified
#check Pack104.Pattern5x174.core
#print axioms Pack104.Pattern5x174.core
#check Pack104.Pattern5x174.tested0
#print axioms Pack104.Pattern5x174.tested0
#check Pack104.Pattern5x174.verified
#print axioms Pack104.Pattern5x174.verified
#check Pack104.Pattern5x182.core
#print axioms Pack104.Pattern5x182.core
#check Pack104.Pattern5x182.tested0
#print axioms Pack104.Pattern5x182.tested0
#check Pack104.Pattern5x182.verified
#print axioms Pack104.Pattern5x182.verified
#check Pack104.Pattern5x135.core
#print axioms Pack104.Pattern5x135.core
#check Pack104.Pattern5x135.tested0
#print axioms Pack104.Pattern5x135.tested0
#check Pack104.Pattern5x135.verified
#print axioms Pack104.Pattern5x135.verified
#check Pack104.Pattern5x150.core
#print axioms Pack104.Pattern5x150.core
#check Pack104.Pattern5x150.tested0
#print axioms Pack104.Pattern5x150.tested0
#check Pack104.Pattern5x150.verified
#print axioms Pack104.Pattern5x150.verified
#check Pack104.Pattern5x046.core
#print axioms Pack104.Pattern5x046.core
#check Pack104.Pattern5x046.tested0
#print axioms Pack104.Pattern5x046.tested0
#check Pack104.Pattern5x046.verified
#print axioms Pack104.Pattern5x046.verified
#check Pack104.Pattern5x076.core
#print axioms Pack104.Pattern5x076.core
#check Pack104.Pattern5x076.tested0
#print axioms Pack104.Pattern5x076.tested0
#check Pack104.Pattern5x076.tested1
#print axioms Pack104.Pattern5x076.tested1
#check Pack104.Pattern5x076.verified
#print axioms Pack104.Pattern5x076.verified
#check Pack104.Pattern5x086.core
#print axioms Pack104.Pattern5x086.core
#check Pack104.Pattern5x086.tested0
#print axioms Pack104.Pattern5x086.tested0
#check Pack104.Pattern5x086.tested1
#print axioms Pack104.Pattern5x086.tested1
#check Pack104.Pattern5x086.verified
#print axioms Pack104.Pattern5x086.verified
#check Pack104.Pattern5x476.core
#print axioms Pack104.Pattern5x476.core
#check Pack104.Pattern5x476.tested0
#print axioms Pack104.Pattern5x476.tested0
#check Pack104.Pattern5x476.verified
#print axioms Pack104.Pattern5x476.verified
#check Pack104.Pattern5x180.core
#print axioms Pack104.Pattern5x180.core
#check Pack104.Pattern5x180.tested0
#print axioms Pack104.Pattern5x180.tested0
#check Pack104.Pattern5x180.verified
#print axioms Pack104.Pattern5x180.verified
#check Pack104.Pattern5x290.core
#print axioms Pack104.Pattern5x290.core
#check Pack104.Pattern5x290.tested0
#print axioms Pack104.Pattern5x290.tested0
#check Pack104.Pattern5x290.verified
#print axioms Pack104.Pattern5x290.verified
#check Pack104.Pattern5x027.core
#print axioms Pack104.Pattern5x027.core
#check Pack104.Pattern5x027.tested0
#print axioms Pack104.Pattern5x027.tested0
#check Pack104.Pattern5x027.tested1
#print axioms Pack104.Pattern5x027.tested1
#check Pack104.Pattern5x027.verified
#print axioms Pack104.Pattern5x027.verified
#check Pack104.Pattern5x222.core
#print axioms Pack104.Pattern5x222.core
#check Pack104.Pattern5x222.tested0
#print axioms Pack104.Pattern5x222.tested0
#check Pack104.Pattern5x222.verified
#print axioms Pack104.Pattern5x222.verified
#check Pack104.Pattern5x102.core
#print axioms Pack104.Pattern5x102.core
#check Pack104.Pattern5x102.tested0
#print axioms Pack104.Pattern5x102.tested0
#check Pack104.Pattern5x102.tested1
#print axioms Pack104.Pattern5x102.tested1
#check Pack104.Pattern5x102.verified
#print axioms Pack104.Pattern5x102.verified
#check Pack104.Pattern5x721.core
#print axioms Pack104.Pattern5x721.core
#check Pack104.Pattern5x721.tested0
#print axioms Pack104.Pattern5x721.tested0
#check Pack104.Pattern5x721.verified
#print axioms Pack104.Pattern5x721.verified
#check Pack104.LedgerC08.proved
#print axioms Pack104.LedgerC08.proved
#check Pack104.LedgerC08.verified
#print axioms Pack104.LedgerC08.verified
#check Pack104.Pattern5x518.core
#print axioms Pack104.Pattern5x518.core
#check Pack104.Pattern5x518.tested0
#print axioms Pack104.Pattern5x518.tested0
#check Pack104.Pattern5x518.verified
#print axioms Pack104.Pattern5x518.verified
#check Pack104.Pattern5x134.core
#print axioms Pack104.Pattern5x134.core
#check Pack104.Pattern5x134.tested0
#print axioms Pack104.Pattern5x134.tested0
#check Pack104.Pattern5x134.tested1
#print axioms Pack104.Pattern5x134.tested1
#check Pack104.Pattern5x134.verified
#print axioms Pack104.Pattern5x134.verified
#check Pack104.Pattern5x137.core
#print axioms Pack104.Pattern5x137.core
#check Pack104.Pattern5x137.tested0
#print axioms Pack104.Pattern5x137.tested0
#check Pack104.Pattern5x137.tested1
#print axioms Pack104.Pattern5x137.tested1
#check Pack104.Pattern5x137.verified
#print axioms Pack104.Pattern5x137.verified
#check Pack104.Pattern5x208.core
#print axioms Pack104.Pattern5x208.core
#check Pack104.Pattern5x208.tested0
#print axioms Pack104.Pattern5x208.tested0
#check Pack104.Pattern5x208.verified
#print axioms Pack104.Pattern5x208.verified
#check Pack104.Pattern5x506.core
#print axioms Pack104.Pattern5x506.core
#check Pack104.Pattern5x506.tested0
#print axioms Pack104.Pattern5x506.tested0
#check Pack104.Pattern5x506.verified
#print axioms Pack104.Pattern5x506.verified
#check Pack104.Pattern5x460.core
#print axioms Pack104.Pattern5x460.core
#check Pack104.Pattern5x460.tested0
#print axioms Pack104.Pattern5x460.tested0
#check Pack104.Pattern5x460.verified
#print axioms Pack104.Pattern5x460.verified
#check Pack104.Pattern5x186.core
#print axioms Pack104.Pattern5x186.core
#check Pack104.Pattern5x186.tested0
#print axioms Pack104.Pattern5x186.tested0
#check Pack104.Pattern5x186.tested1
#print axioms Pack104.Pattern5x186.tested1
#check Pack104.Pattern5x186.verified
#print axioms Pack104.Pattern5x186.verified
#check Pack104.Pattern5x020.core
#print axioms Pack104.Pattern5x020.core
#check Pack104.Pattern5x020.tested0
#print axioms Pack104.Pattern5x020.tested0
#check Pack104.Pattern5x020.tested1
#print axioms Pack104.Pattern5x020.tested1
#check Pack104.Pattern5x020.verified
#print axioms Pack104.Pattern5x020.verified
#check Pack104.Pattern5x145.core
#print axioms Pack104.Pattern5x145.core
#check Pack104.Pattern5x145.tested0
#print axioms Pack104.Pattern5x145.tested0
#check Pack104.Pattern5x145.verified
#print axioms Pack104.Pattern5x145.verified
#check Pack104.Pattern5x179.core
#print axioms Pack104.Pattern5x179.core
#check Pack104.Pattern5x179.tested0
#print axioms Pack104.Pattern5x179.tested0
#check Pack104.Pattern5x179.verified
#print axioms Pack104.Pattern5x179.verified
#check Pack104.Pattern5x140.core
#print axioms Pack104.Pattern5x140.core
#check Pack104.Pattern5x140.tested0
#print axioms Pack104.Pattern5x140.tested0
#check Pack104.Pattern5x140.tested1
#print axioms Pack104.Pattern5x140.tested1
#check Pack104.Pattern5x140.verified
#print axioms Pack104.Pattern5x140.verified
#check Pack104.Pattern5x286.core
#print axioms Pack104.Pattern5x286.core
#check Pack104.Pattern5x286.tested0
#print axioms Pack104.Pattern5x286.tested0
#check Pack104.Pattern5x286.verified
#print axioms Pack104.Pattern5x286.verified
#check Pack104.Pattern5x318.core
#print axioms Pack104.Pattern5x318.core
#check Pack104.Pattern5x318.tested0
#print axioms Pack104.Pattern5x318.tested0
#check Pack104.Pattern5x318.verified
#print axioms Pack104.Pattern5x318.verified
#check Pack104.Pattern5x119.core
#print axioms Pack104.Pattern5x119.core
#check Pack104.Pattern5x119.tested0
#print axioms Pack104.Pattern5x119.tested0
#check Pack104.Pattern5x119.tested1
#print axioms Pack104.Pattern5x119.tested1
#check Pack104.Pattern5x119.verified
#print axioms Pack104.Pattern5x119.verified
#check Pack104.Pattern5x016.core
#print axioms Pack104.Pattern5x016.core
#check Pack104.Pattern5x016.tested0
#print axioms Pack104.Pattern5x016.tested0
#check Pack104.Pattern5x016.tested1
#print axioms Pack104.Pattern5x016.tested1
#check Pack104.Pattern5x016.verified
#print axioms Pack104.Pattern5x016.verified
#check Pack104.Pattern5x172.core
#print axioms Pack104.Pattern5x172.core
#check Pack104.Pattern5x172.tested0
#print axioms Pack104.Pattern5x172.tested0
#check Pack104.Pattern5x172.verified
#print axioms Pack104.Pattern5x172.verified
#check Pack104.Pattern5x121.core
#print axioms Pack104.Pattern5x121.core
#check Pack104.Pattern5x121.tested0
#print axioms Pack104.Pattern5x121.tested0
#check Pack104.Pattern5x121.verified
#print axioms Pack104.Pattern5x121.verified
#check Pack104.Pattern5x125.core
#print axioms Pack104.Pattern5x125.core
#check Pack104.Pattern5x125.tested0
#print axioms Pack104.Pattern5x125.tested0
#check Pack104.Pattern5x125.tested1
#print axioms Pack104.Pattern5x125.tested1
#check Pack104.Pattern5x125.verified
#print axioms Pack104.Pattern5x125.verified
#check Pack104.Pattern5x512.core
#print axioms Pack104.Pattern5x512.core
#check Pack104.Pattern5x512.tested0
#print axioms Pack104.Pattern5x512.tested0
#check Pack104.Pattern5x512.verified
#print axioms Pack104.Pattern5x512.verified
#check Pack104.Pattern5x029.core
#print axioms Pack104.Pattern5x029.core
#check Pack104.Pattern5x029.tested0
#print axioms Pack104.Pattern5x029.tested0
#check Pack104.Pattern5x029.tested1
#print axioms Pack104.Pattern5x029.tested1
#check Pack104.Pattern5x029.verified
#print axioms Pack104.Pattern5x029.verified
#check Pack104.Pattern5x095.core
#print axioms Pack104.Pattern5x095.core
#check Pack104.Pattern5x095.tested0
#print axioms Pack104.Pattern5x095.tested0
#check Pack104.Pattern5x095.tested1
#print axioms Pack104.Pattern5x095.tested1
#check Pack104.Pattern5x095.verified
#print axioms Pack104.Pattern5x095.verified
#check Pack104.Pattern5x060.core
#print axioms Pack104.Pattern5x060.core
#check Pack104.Pattern5x060.tested0
#print axioms Pack104.Pattern5x060.tested0
#check Pack104.Pattern5x060.tested1
#print axioms Pack104.Pattern5x060.tested1
#check Pack104.Pattern5x060.verified
#print axioms Pack104.Pattern5x060.verified
#check Pack104.LedgerC09.proved
#print axioms Pack104.LedgerC09.proved
#check Pack104.LedgerC09.verified
#print axioms Pack104.LedgerC09.verified
#check Pack104.Pattern5x213.core
#print axioms Pack104.Pattern5x213.core
#check Pack104.Pattern5x213.tested0
#print axioms Pack104.Pattern5x213.tested0
#check Pack104.Pattern5x213.verified
#print axioms Pack104.Pattern5x213.verified
#check Pack104.Pattern5x157.core
#print axioms Pack104.Pattern5x157.core
#check Pack104.Pattern5x157.tested0
#print axioms Pack104.Pattern5x157.tested0
#check Pack104.Pattern5x157.verified
#print axioms Pack104.Pattern5x157.verified
#check Pack104.Pattern5x159.core
#print axioms Pack104.Pattern5x159.core
#check Pack104.Pattern5x159.tested0
#print axioms Pack104.Pattern5x159.tested0
#check Pack104.Pattern5x159.tested1
#print axioms Pack104.Pattern5x159.tested1
#check Pack104.Pattern5x159.verified
#print axioms Pack104.Pattern5x159.verified
#check Pack104.Pattern5x024.core
#print axioms Pack104.Pattern5x024.core
#check Pack104.Pattern5x024.tested0
#print axioms Pack104.Pattern5x024.tested0
#check Pack104.Pattern5x024.tested1
#print axioms Pack104.Pattern5x024.tested1
#check Pack104.Pattern5x024.verified
#print axioms Pack104.Pattern5x024.verified
#check Pack104.Pattern5x283.core
#print axioms Pack104.Pattern5x283.core
#check Pack104.Pattern5x283.tested0
#print axioms Pack104.Pattern5x283.tested0
#check Pack104.Pattern5x283.verified
#print axioms Pack104.Pattern5x283.verified
#check Pack104.Pattern5x115.core
#print axioms Pack104.Pattern5x115.core
#check Pack104.Pattern5x115.tested0
#print axioms Pack104.Pattern5x115.tested0
#check Pack104.Pattern5x115.verified
#print axioms Pack104.Pattern5x115.verified
#check Pack104.Pattern5x057.core
#print axioms Pack104.Pattern5x057.core
#check Pack104.Pattern5x057.tested0
#print axioms Pack104.Pattern5x057.tested0
#check Pack104.Pattern5x057.tested1
#print axioms Pack104.Pattern5x057.tested1
#check Pack104.Pattern5x057.verified
#print axioms Pack104.Pattern5x057.verified
#check Pack104.Pattern5x308.core
#print axioms Pack104.Pattern5x308.core
#check Pack104.Pattern5x308.tested0
#print axioms Pack104.Pattern5x308.tested0
#check Pack104.Pattern5x308.verified
#print axioms Pack104.Pattern5x308.verified
#check Pack104.Pattern5x105.core
#print axioms Pack104.Pattern5x105.core
#check Pack104.Pattern5x105.tested0
#print axioms Pack104.Pattern5x105.tested0
#check Pack104.Pattern5x105.tested1
#print axioms Pack104.Pattern5x105.tested1
#check Pack104.Pattern5x105.verified
#print axioms Pack104.Pattern5x105.verified
#check Pack104.Pattern5x292.core
#print axioms Pack104.Pattern5x292.core
#check Pack104.Pattern5x292.tested0
#print axioms Pack104.Pattern5x292.tested0
#check Pack104.Pattern5x292.verified
#print axioms Pack104.Pattern5x292.verified
#check Pack104.Pattern5x219.core
#print axioms Pack104.Pattern5x219.core
#check Pack104.Pattern5x219.tested0
#print axioms Pack104.Pattern5x219.tested0
#check Pack104.Pattern5x219.verified
#print axioms Pack104.Pattern5x219.verified
#check Pack104.Pattern5x141.core
#print axioms Pack104.Pattern5x141.core
#check Pack104.Pattern5x141.tested0
#print axioms Pack104.Pattern5x141.tested0
#check Pack104.Pattern5x141.tested1
#print axioms Pack104.Pattern5x141.tested1
#check Pack104.Pattern5x141.verified
#print axioms Pack104.Pattern5x141.verified
#check Pack104.Pattern5x053.core
#print axioms Pack104.Pattern5x053.core
#check Pack104.Pattern5x053.tested0
#print axioms Pack104.Pattern5x053.tested0
#check Pack104.Pattern5x053.tested1
#print axioms Pack104.Pattern5x053.tested1
#check Pack104.Pattern5x053.verified
#print axioms Pack104.Pattern5x053.verified
#check Pack104.Pattern5x034.core
#print axioms Pack104.Pattern5x034.core
#check Pack104.Pattern5x034.tested0
#print axioms Pack104.Pattern5x034.tested0
#check Pack104.Pattern5x034.tested1
#print axioms Pack104.Pattern5x034.tested1
#check Pack104.Pattern5x034.verified
#print axioms Pack104.Pattern5x034.verified
#check Pack104.Pattern5x210.core
#print axioms Pack104.Pattern5x210.core
#check Pack104.Pattern5x210.tested0
#print axioms Pack104.Pattern5x210.tested0
#check Pack104.Pattern5x210.verified
#print axioms Pack104.Pattern5x210.verified
#check Pack104.Pattern5x244.core
#print axioms Pack104.Pattern5x244.core
#check Pack104.Pattern5x244.tested0
#print axioms Pack104.Pattern5x244.tested0
#check Pack104.Pattern5x244.verified
#print axioms Pack104.Pattern5x244.verified
#check Pack104.Pattern5x489.core
#print axioms Pack104.Pattern5x489.core
#check Pack104.Pattern5x489.tested0
#print axioms Pack104.Pattern5x489.tested0
#check Pack104.Pattern5x489.verified
#print axioms Pack104.Pattern5x489.verified
#check Pack104.Pattern5x132.core
#print axioms Pack104.Pattern5x132.core
#check Pack104.Pattern5x132.tested0
#print axioms Pack104.Pattern5x132.tested0
#check Pack104.Pattern5x132.tested1
#print axioms Pack104.Pattern5x132.tested1
#check Pack104.Pattern5x132.verified
#print axioms Pack104.Pattern5x132.verified
#check Pack104.Pattern5x067.core
#print axioms Pack104.Pattern5x067.core
#check Pack104.Pattern5x067.tested0
#print axioms Pack104.Pattern5x067.tested0
#check Pack104.Pattern5x067.tested1
#print axioms Pack104.Pattern5x067.tested1
#check Pack104.Pattern5x067.verified
#print axioms Pack104.Pattern5x067.verified
#check Pack104.Pattern5x468.core
#print axioms Pack104.Pattern5x468.core
#check Pack104.Pattern5x468.tested0
#print axioms Pack104.Pattern5x468.tested0
#check Pack104.Pattern5x468.verified
#print axioms Pack104.Pattern5x468.verified
#check Pack104.Pattern5x323.core
#print axioms Pack104.Pattern5x323.core
#check Pack104.Pattern5x323.tested0
#print axioms Pack104.Pattern5x323.tested0
#check Pack104.Pattern5x323.verified
#print axioms Pack104.Pattern5x323.verified
#check Pack104.Pattern5x265.core
#print axioms Pack104.Pattern5x265.core
#check Pack104.Pattern5x265.tested0
#print axioms Pack104.Pattern5x265.tested0
#check Pack104.Pattern5x265.verified
#print axioms Pack104.Pattern5x265.verified
#check Pack104.LedgerC10.proved
#print axioms Pack104.LedgerC10.proved
#check Pack104.LedgerC10.verified
#print axioms Pack104.LedgerC10.verified
#check Pack104.Pattern5x093.core
#print axioms Pack104.Pattern5x093.core
#check Pack104.Pattern5x093.tested0
#print axioms Pack104.Pattern5x093.tested0
#check Pack104.Pattern5x093.tested1
#print axioms Pack104.Pattern5x093.tested1
#check Pack104.Pattern5x093.verified
#print axioms Pack104.Pattern5x093.verified
#check Pack104.Pattern5x065.core
#print axioms Pack104.Pattern5x065.core
#check Pack104.Pattern5x065.tested0
#print axioms Pack104.Pattern5x065.tested0
#check Pack104.Pattern5x065.verified
#print axioms Pack104.Pattern5x065.verified
#check Pack104.Pattern5x061.core
#print axioms Pack104.Pattern5x061.core
#check Pack104.Pattern5x061.tested0
#print axioms Pack104.Pattern5x061.tested0
#check Pack104.Pattern5x061.tested1
#print axioms Pack104.Pattern5x061.tested1
#check Pack104.Pattern5x061.verified
#print axioms Pack104.Pattern5x061.verified
#check Pack104.Pattern5x181.core
#print axioms Pack104.Pattern5x181.core
#check Pack104.Pattern5x181.tested0
#print axioms Pack104.Pattern5x181.tested0
#check Pack104.Pattern5x181.verified
#print axioms Pack104.Pattern5x181.verified
#check Pack104.Pattern5x006.core
#print axioms Pack104.Pattern5x006.core
#check Pack104.Pattern5x006.tested0
#print axioms Pack104.Pattern5x006.tested0
#check Pack104.Pattern5x006.tested1
#print axioms Pack104.Pattern5x006.tested1
#check Pack104.Pattern5x006.verified
#print axioms Pack104.Pattern5x006.verified
#check Pack104.Pattern5x136.core
#print axioms Pack104.Pattern5x136.core
#check Pack104.Pattern5x136.tested0
#print axioms Pack104.Pattern5x136.tested0
#check Pack104.Pattern5x136.tested1
#print axioms Pack104.Pattern5x136.tested1
#check Pack104.Pattern5x136.verified
#print axioms Pack104.Pattern5x136.verified
#check Pack104.Pattern5x169.core
#print axioms Pack104.Pattern5x169.core
#check Pack104.Pattern5x169.tested0
#print axioms Pack104.Pattern5x169.tested0
#check Pack104.Pattern5x169.verified
#print axioms Pack104.Pattern5x169.verified
#check Pack104.Pattern5x083.core
#print axioms Pack104.Pattern5x083.core
#check Pack104.Pattern5x083.tested0
#print axioms Pack104.Pattern5x083.tested0
#check Pack104.Pattern5x083.tested1
#print axioms Pack104.Pattern5x083.tested1
#check Pack104.Pattern5x083.verified
#print axioms Pack104.Pattern5x083.verified
#check Pack104.Pattern5x270.core
#print axioms Pack104.Pattern5x270.core
#check Pack104.Pattern5x270.tested0
#print axioms Pack104.Pattern5x270.tested0
#check Pack104.Pattern5x270.verified
#print axioms Pack104.Pattern5x270.verified
#check Pack104.Pattern5x249.core
#print axioms Pack104.Pattern5x249.core
#check Pack104.Pattern5x249.tested0
#print axioms Pack104.Pattern5x249.tested0
#check Pack104.Pattern5x249.verified
#print axioms Pack104.Pattern5x249.verified
#check Pack104.Pattern5x763.core
#print axioms Pack104.Pattern5x763.core
#check Pack104.Pattern5x763.tested0
#print axioms Pack104.Pattern5x763.tested0
#check Pack104.Pattern5x763.verified
#print axioms Pack104.Pattern5x763.verified
#check Pack104.Pattern5x324.core
#print axioms Pack104.Pattern5x324.core
#check Pack104.Pattern5x324.tested0
#print axioms Pack104.Pattern5x324.tested0
#check Pack104.Pattern5x324.verified
#print axioms Pack104.Pattern5x324.verified
#check Pack104.Pattern5x314.core
#print axioms Pack104.Pattern5x314.core
#check Pack104.Pattern5x314.tested0
#print axioms Pack104.Pattern5x314.tested0
#check Pack104.Pattern5x314.verified
#print axioms Pack104.Pattern5x314.verified
#check Pack104.Pattern5x004.core
#print axioms Pack104.Pattern5x004.core
#check Pack104.Pattern5x004.tested0
#print axioms Pack104.Pattern5x004.tested0
#check Pack104.Pattern5x004.tested1
#print axioms Pack104.Pattern5x004.tested1
#check Pack104.Pattern5x004.verified
#print axioms Pack104.Pattern5x004.verified
#check Pack104.Pattern5x129.core
#print axioms Pack104.Pattern5x129.core
#check Pack104.Pattern5x129.tested0
#print axioms Pack104.Pattern5x129.tested0
#check Pack104.Pattern5x129.verified
#print axioms Pack104.Pattern5x129.verified
#check Pack104.Pattern5x074.core
#print axioms Pack104.Pattern5x074.core
#check Pack104.Pattern5x074.tested0
#print axioms Pack104.Pattern5x074.tested0
#check Pack104.Pattern5x074.tested1
#print axioms Pack104.Pattern5x074.tested1
#check Pack104.Pattern5x074.verified
#print axioms Pack104.Pattern5x074.verified
#check Pack104.Pattern5x073.core
#print axioms Pack104.Pattern5x073.core
#check Pack104.Pattern5x073.tested0
#print axioms Pack104.Pattern5x073.tested0
#check Pack104.Pattern5x073.tested1
#print axioms Pack104.Pattern5x073.tested1
#check Pack104.Pattern5x073.verified
#print axioms Pack104.Pattern5x073.verified
#check Pack104.Pattern5x094.core
#print axioms Pack104.Pattern5x094.core
#check Pack104.Pattern5x094.tested0
#print axioms Pack104.Pattern5x094.tested0
#check Pack104.Pattern5x094.tested1
#print axioms Pack104.Pattern5x094.tested1
#check Pack104.Pattern5x094.verified
#print axioms Pack104.Pattern5x094.verified
#check Pack104.Pattern5x160.core
#print axioms Pack104.Pattern5x160.core
#check Pack104.Pattern5x160.tested0
#print axioms Pack104.Pattern5x160.tested0
#check Pack104.Pattern5x160.verified
#print axioms Pack104.Pattern5x160.verified
#check Pack104.Pattern5x109.core
#print axioms Pack104.Pattern5x109.core
#check Pack104.Pattern5x109.tested0
#print axioms Pack104.Pattern5x109.tested0
#check Pack104.Pattern5x109.verified
#print axioms Pack104.Pattern5x109.verified
#check Pack104.Pattern5x228.core
#print axioms Pack104.Pattern5x228.core
#check Pack104.Pattern5x228.tested0
#print axioms Pack104.Pattern5x228.tested0
#check Pack104.Pattern5x228.verified
#print axioms Pack104.Pattern5x228.verified
#check Pack104.Pattern5x212.core
#print axioms Pack104.Pattern5x212.core
#check Pack104.Pattern5x212.tested0
#print axioms Pack104.Pattern5x212.tested0
#check Pack104.Pattern5x212.verified
#print axioms Pack104.Pattern5x212.verified
#check Pack104.LedgerC11.proved
#print axioms Pack104.LedgerC11.proved
#check Pack104.LedgerC11.verified
#print axioms Pack104.LedgerC11.verified
#check Pack104.Pattern5x311.core
#print axioms Pack104.Pattern5x311.core
#check Pack104.Pattern5x311.tested0
#print axioms Pack104.Pattern5x311.tested0
#check Pack104.Pattern5x311.verified
#print axioms Pack104.Pattern5x311.verified
#check Pack104.Pattern5x224.core
#print axioms Pack104.Pattern5x224.core
#check Pack104.Pattern5x224.tested0
#print axioms Pack104.Pattern5x224.tested0
#check Pack104.Pattern5x224.verified
#print axioms Pack104.Pattern5x224.verified
#check Pack104.Pattern5x098.core
#print axioms Pack104.Pattern5x098.core
#check Pack104.Pattern5x098.tested0
#print axioms Pack104.Pattern5x098.tested0
#check Pack104.Pattern5x098.tested1
#print axioms Pack104.Pattern5x098.tested1
#check Pack104.Pattern5x098.verified
#print axioms Pack104.Pattern5x098.verified
#check Pack104.Pattern5x218.core
#print axioms Pack104.Pattern5x218.core
#check Pack104.Pattern5x218.tested0
#print axioms Pack104.Pattern5x218.tested0
#check Pack104.Pattern5x218.verified
#print axioms Pack104.Pattern5x218.verified
#check Pack104.Pattern5x287.core
#print axioms Pack104.Pattern5x287.core
#check Pack104.Pattern5x287.tested0
#print axioms Pack104.Pattern5x287.tested0
#check Pack104.Pattern5x287.verified
#print axioms Pack104.Pattern5x287.verified
#check Pack104.Pattern5x768.core
#print axioms Pack104.Pattern5x768.core
#check Pack104.Pattern5x768.tested0
#print axioms Pack104.Pattern5x768.tested0
#check Pack104.Pattern5x768.verified
#print axioms Pack104.Pattern5x768.verified
#check Pack104.Pattern5x064.core
#print axioms Pack104.Pattern5x064.core
#check Pack104.Pattern5x064.tested0
#print axioms Pack104.Pattern5x064.tested0
#check Pack104.Pattern5x064.verified
#print axioms Pack104.Pattern5x064.verified
#check Pack104.Pattern5x477.core
#print axioms Pack104.Pattern5x477.core
#check Pack104.Pattern5x477.tested0
#print axioms Pack104.Pattern5x477.tested0
#check Pack104.Pattern5x477.verified
#print axioms Pack104.Pattern5x477.verified
#check Pack104.Pattern5x198.core
#print axioms Pack104.Pattern5x198.core
#check Pack104.Pattern5x198.tested0
#print axioms Pack104.Pattern5x198.tested0
#check Pack104.Pattern5x198.verified
#print axioms Pack104.Pattern5x198.verified
#check Pack104.Pattern5x077.core
#print axioms Pack104.Pattern5x077.core
#check Pack104.Pattern5x077.tested0
#print axioms Pack104.Pattern5x077.tested0
#check Pack104.Pattern5x077.tested1
#print axioms Pack104.Pattern5x077.tested1
#check Pack104.Pattern5x077.verified
#print axioms Pack104.Pattern5x077.verified
#check Pack104.Pattern5x012.core
#print axioms Pack104.Pattern5x012.core
#check Pack104.Pattern5x012.tested0
#print axioms Pack104.Pattern5x012.tested0
#check Pack104.Pattern5x012.tested1
#print axioms Pack104.Pattern5x012.tested1
#check Pack104.Pattern5x012.verified
#print axioms Pack104.Pattern5x012.verified
#check Pack104.Pattern5x031.core
#print axioms Pack104.Pattern5x031.core
#check Pack104.Pattern5x031.tested0
#print axioms Pack104.Pattern5x031.tested0
#check Pack104.Pattern5x031.tested1
#print axioms Pack104.Pattern5x031.tested1
#check Pack104.Pattern5x031.verified
#print axioms Pack104.Pattern5x031.verified
#check Pack104.Pattern5x015.core
#print axioms Pack104.Pattern5x015.core
#check Pack104.Pattern5x015.tested0
#print axioms Pack104.Pattern5x015.tested0
#check Pack104.Pattern5x015.tested1
#print axioms Pack104.Pattern5x015.tested1
#check Pack104.Pattern5x015.verified
#print axioms Pack104.Pattern5x015.verified
#check Pack104.Pattern5x211.core
#print axioms Pack104.Pattern5x211.core
#check Pack104.Pattern5x211.tested0
#print axioms Pack104.Pattern5x211.tested0
#check Pack104.Pattern5x211.verified
#print axioms Pack104.Pattern5x211.verified
#check Pack104.Pattern5x496.core
#print axioms Pack104.Pattern5x496.core
#check Pack104.Pattern5x496.tested0
#print axioms Pack104.Pattern5x496.tested0
#check Pack104.Pattern5x496.verified
#print axioms Pack104.Pattern5x496.verified
#check Pack104.Pattern5x139.core
#print axioms Pack104.Pattern5x139.core
#check Pack104.Pattern5x139.tested0
#print axioms Pack104.Pattern5x139.tested0
#check Pack104.Pattern5x139.tested1
#print axioms Pack104.Pattern5x139.tested1
#check Pack104.Pattern5x139.verified
#print axioms Pack104.Pattern5x139.verified
#check Pack104.Pattern5x675.core
#print axioms Pack104.Pattern5x675.core
#check Pack104.Pattern5x675.tested0
#print axioms Pack104.Pattern5x675.tested0
#check Pack104.Pattern5x675.verified
#print axioms Pack104.Pattern5x675.verified
#check Pack104.Pattern5x045.core
#print axioms Pack104.Pattern5x045.core
#check Pack104.Pattern5x045.tested0
#print axioms Pack104.Pattern5x045.tested0
#check Pack104.Pattern5x045.tested1
#print axioms Pack104.Pattern5x045.tested1
#check Pack104.Pattern5x045.verified
#print axioms Pack104.Pattern5x045.verified
#check Pack104.Pattern5x185.core
#print axioms Pack104.Pattern5x185.core
#check Pack104.Pattern5x185.tested0
#print axioms Pack104.Pattern5x185.tested0
#check Pack104.Pattern5x185.tested1
#print axioms Pack104.Pattern5x185.tested1
#check Pack104.Pattern5x185.verified
#print axioms Pack104.Pattern5x185.verified
#check Pack104.Pattern5x090.core
#print axioms Pack104.Pattern5x090.core
#check Pack104.Pattern5x090.tested0
#print axioms Pack104.Pattern5x090.tested0
#check Pack104.Pattern5x090.verified
#print axioms Pack104.Pattern5x090.verified
#check Pack104.Pattern5x081.core
#print axioms Pack104.Pattern5x081.core
#check Pack104.Pattern5x081.tested0
#print axioms Pack104.Pattern5x081.tested0
#check Pack104.Pattern5x081.tested1
#print axioms Pack104.Pattern5x081.tested1
#check Pack104.Pattern5x081.verified
#print axioms Pack104.Pattern5x081.verified
#check Pack104.Pattern5x736.core
#print axioms Pack104.Pattern5x736.core
#check Pack104.Pattern5x736.tested0
#print axioms Pack104.Pattern5x736.tested0
#check Pack104.Pattern5x736.verified
#print axioms Pack104.Pattern5x736.verified
#check Pack104.LedgerC12.proved
#print axioms Pack104.LedgerC12.proved
#check Pack104.LedgerC12.verified
#print axioms Pack104.LedgerC12.verified
#check Pack104.Pattern5x717.core
#print axioms Pack104.Pattern5x717.core
#check Pack104.Pattern5x717.tested0
#print axioms Pack104.Pattern5x717.tested0
#check Pack104.Pattern5x717.verified
#print axioms Pack104.Pattern5x717.verified
#check Pack104.Pattern5x266.core
#print axioms Pack104.Pattern5x266.core
#check Pack104.Pattern5x266.tested0
#print axioms Pack104.Pattern5x266.tested0
#check Pack104.Pattern5x266.verified
#print axioms Pack104.Pattern5x266.verified
#check Pack104.Pattern5x018.core
#print axioms Pack104.Pattern5x018.core
#check Pack104.Pattern5x018.tested0
#print axioms Pack104.Pattern5x018.tested0
#check Pack104.Pattern5x018.tested1
#print axioms Pack104.Pattern5x018.tested1
#check Pack104.Pattern5x018.verified
#print axioms Pack104.Pattern5x018.verified
#check Pack104.Pattern5x259.core
#print axioms Pack104.Pattern5x259.core
#check Pack104.Pattern5x259.tested0
#print axioms Pack104.Pattern5x259.tested0
#check Pack104.Pattern5x259.verified
#print axioms Pack104.Pattern5x259.verified
#check Pack104.Pattern5x162.core
#print axioms Pack104.Pattern5x162.core
#check Pack104.Pattern5x162.tested0
#print axioms Pack104.Pattern5x162.tested0
#check Pack104.Pattern5x162.tested1
#print axioms Pack104.Pattern5x162.tested1
#check Pack104.Pattern5x162.verified
#print axioms Pack104.Pattern5x162.verified
#check Pack104.Pattern5x223.core
#print axioms Pack104.Pattern5x223.core
#check Pack104.Pattern5x223.tested0
#print axioms Pack104.Pattern5x223.tested0
#check Pack104.Pattern5x223.verified
#print axioms Pack104.Pattern5x223.verified
#check Pack104.Pattern5x220.core
#print axioms Pack104.Pattern5x220.core
#check Pack104.Pattern5x220.tested0
#print axioms Pack104.Pattern5x220.tested0
#check Pack104.Pattern5x220.verified
#print axioms Pack104.Pattern5x220.verified
#check Pack104.Pattern5x184.core
#print axioms Pack104.Pattern5x184.core
#check Pack104.Pattern5x184.tested0
#print axioms Pack104.Pattern5x184.tested0
#check Pack104.Pattern5x184.tested1
#print axioms Pack104.Pattern5x184.tested1
#check Pack104.Pattern5x184.verified
#print axioms Pack104.Pattern5x184.verified
#check Pack104.Pattern5x028.core
#print axioms Pack104.Pattern5x028.core
#check Pack104.Pattern5x028.tested0
#print axioms Pack104.Pattern5x028.tested0
#check Pack104.Pattern5x028.tested1
#print axioms Pack104.Pattern5x028.tested1
#check Pack104.Pattern5x028.verified
#print axioms Pack104.Pattern5x028.verified
#check Pack104.Pattern5x158.core
#print axioms Pack104.Pattern5x158.core
#check Pack104.Pattern5x158.tested0
#print axioms Pack104.Pattern5x158.tested0
#check Pack104.Pattern5x158.verified
#print axioms Pack104.Pattern5x158.verified
#check Pack104.Pattern5x651.core
#print axioms Pack104.Pattern5x651.core
#check Pack104.Pattern5x651.tested0
#print axioms Pack104.Pattern5x651.tested0
#check Pack104.Pattern5x651.verified
#print axioms Pack104.Pattern5x651.verified
#check Pack104.Pattern5x327.core
#print axioms Pack104.Pattern5x327.core
#check Pack104.Pattern5x327.tested0
#print axioms Pack104.Pattern5x327.tested0
#check Pack104.Pattern5x327.verified
#print axioms Pack104.Pattern5x327.verified
#check Pack104.Pattern5x271.core
#print axioms Pack104.Pattern5x271.core
#check Pack104.Pattern5x271.tested0
#print axioms Pack104.Pattern5x271.tested0
#check Pack104.Pattern5x271.verified
#print axioms Pack104.Pattern5x271.verified
#check Pack104.Pattern5x032.core
#print axioms Pack104.Pattern5x032.core
#check Pack104.Pattern5x032.tested0
#print axioms Pack104.Pattern5x032.tested0
#check Pack104.Pattern5x032.tested1
#print axioms Pack104.Pattern5x032.tested1
#check Pack104.Pattern5x032.verified
#print axioms Pack104.Pattern5x032.verified
#check Pack104.Pattern5x164.core
#print axioms Pack104.Pattern5x164.core
#check Pack104.Pattern5x164.tested0
#print axioms Pack104.Pattern5x164.tested0
#check Pack104.Pattern5x164.tested1
#print axioms Pack104.Pattern5x164.tested1
#check Pack104.Pattern5x164.verified
#print axioms Pack104.Pattern5x164.verified
#check Pack104.Pattern5x066.core
#print axioms Pack104.Pattern5x066.core
#check Pack104.Pattern5x066.tested0
#print axioms Pack104.Pattern5x066.tested0
#check Pack104.Pattern5x066.tested1
#print axioms Pack104.Pattern5x066.tested1
#check Pack104.Pattern5x066.verified
#print axioms Pack104.Pattern5x066.verified
#check Pack104.Pattern5x258.core
#print axioms Pack104.Pattern5x258.core
#check Pack104.Pattern5x258.tested0
#print axioms Pack104.Pattern5x258.tested0
#check Pack104.Pattern5x258.verified
#print axioms Pack104.Pattern5x258.verified
#check Pack104.Pattern5x146.core
#print axioms Pack104.Pattern5x146.core
#check Pack104.Pattern5x146.tested0
#print axioms Pack104.Pattern5x146.tested0
#check Pack104.Pattern5x146.tested1
#print axioms Pack104.Pattern5x146.tested1
#check Pack104.Pattern5x146.verified
#print axioms Pack104.Pattern5x146.verified
#check Pack104.Pattern5x503.core
#print axioms Pack104.Pattern5x503.core
#check Pack104.Pattern5x503.tested0
#print axioms Pack104.Pattern5x503.tested0
#check Pack104.Pattern5x503.verified
#print axioms Pack104.Pattern5x503.verified
#check Pack104.Pattern5x008.core
#print axioms Pack104.Pattern5x008.core
#check Pack104.Pattern5x008.tested0
#print axioms Pack104.Pattern5x008.tested0
#check Pack104.Pattern5x008.tested1
#print axioms Pack104.Pattern5x008.tested1
#check Pack104.Pattern5x008.verified
#print axioms Pack104.Pattern5x008.verified
#check Pack104.Pattern5x281.core
#print axioms Pack104.Pattern5x281.core
#check Pack104.Pattern5x281.tested0
#print axioms Pack104.Pattern5x281.tested0
#check Pack104.Pattern5x281.verified
#print axioms Pack104.Pattern5x281.verified
#check Pack104.Pattern5x003.core
#print axioms Pack104.Pattern5x003.core
#check Pack104.Pattern5x003.tested0
#print axioms Pack104.Pattern5x003.tested0
#check Pack104.Pattern5x003.tested1
#print axioms Pack104.Pattern5x003.tested1
#check Pack104.Pattern5x003.verified
#print axioms Pack104.Pattern5x003.verified
#check Pack104.LedgerC13.proved
#print axioms Pack104.LedgerC13.proved
#check Pack104.LedgerC13.verified
#print axioms Pack104.LedgerC13.verified
#check Pack104.Pattern5x277.core
#print axioms Pack104.Pattern5x277.core
#check Pack104.Pattern5x277.tested0
#print axioms Pack104.Pattern5x277.tested0
#check Pack104.Pattern5x277.verified
#print axioms Pack104.Pattern5x277.verified
#check Pack104.Pattern5x111.core
#print axioms Pack104.Pattern5x111.core
#check Pack104.Pattern5x111.tested0
#print axioms Pack104.Pattern5x111.tested0
#check Pack104.Pattern5x111.tested1
#print axioms Pack104.Pattern5x111.tested1
#check Pack104.Pattern5x111.verified
#print axioms Pack104.Pattern5x111.verified
#check Pack104.Pattern5x493.core
#print axioms Pack104.Pattern5x493.core
#check Pack104.Pattern5x493.tested0
#print axioms Pack104.Pattern5x493.tested0
#check Pack104.Pattern5x493.verified
#print axioms Pack104.Pattern5x493.verified
#check Pack104.Pattern5x239.core
#print axioms Pack104.Pattern5x239.core
#check Pack104.Pattern5x239.tested0
#print axioms Pack104.Pattern5x239.tested0
#check Pack104.Pattern5x239.verified
#print axioms Pack104.Pattern5x239.verified
#check Pack104.Pattern5x013.core
#print axioms Pack104.Pattern5x013.core
#check Pack104.Pattern5x013.tested0
#print axioms Pack104.Pattern5x013.tested0
#check Pack104.Pattern5x013.tested1
#print axioms Pack104.Pattern5x013.tested1
#check Pack104.Pattern5x013.verified
#print axioms Pack104.Pattern5x013.verified
#check Pack104.Pattern5x485.core
#print axioms Pack104.Pattern5x485.core
#check Pack104.Pattern5x485.tested0
#print axioms Pack104.Pattern5x485.tested0
#check Pack104.Pattern5x485.verified
#print axioms Pack104.Pattern5x485.verified
#check Pack104.Pattern5x285.core
#print axioms Pack104.Pattern5x285.core
#check Pack104.Pattern5x285.tested0
#print axioms Pack104.Pattern5x285.tested0
#check Pack104.Pattern5x285.verified
#print axioms Pack104.Pattern5x285.verified
#check Pack104.Pattern5x490.core
#print axioms Pack104.Pattern5x490.core
#check Pack104.Pattern5x490.tested0
#print axioms Pack104.Pattern5x490.tested0
#check Pack104.Pattern5x490.verified
#print axioms Pack104.Pattern5x490.verified
#check Pack104.Pattern5x241.core
#print axioms Pack104.Pattern5x241.core
#check Pack104.Pattern5x241.tested0
#print axioms Pack104.Pattern5x241.tested0
#check Pack104.Pattern5x241.verified
#print axioms Pack104.Pattern5x241.verified
#check Pack104.Pattern5x055.core
#print axioms Pack104.Pattern5x055.core
#check Pack104.Pattern5x055.tested0
#print axioms Pack104.Pattern5x055.tested0
#check Pack104.Pattern5x055.tested1
#print axioms Pack104.Pattern5x055.tested1
#check Pack104.Pattern5x055.verified
#print axioms Pack104.Pattern5x055.verified
#check Pack104.Pattern5x759.core
#print axioms Pack104.Pattern5x759.core
#check Pack104.Pattern5x759.tested0
#print axioms Pack104.Pattern5x759.tested0
#check Pack104.Pattern5x759.verified
#print axioms Pack104.Pattern5x759.verified
#check Pack104.Pattern5x123.core
#print axioms Pack104.Pattern5x123.core
#check Pack104.Pattern5x123.tested0
#print axioms Pack104.Pattern5x123.tested0
#check Pack104.Pattern5x123.tested1
#print axioms Pack104.Pattern5x123.tested1
#check Pack104.Pattern5x123.verified
#print axioms Pack104.Pattern5x123.verified
#check Pack104.Pattern5x471.core
#print axioms Pack104.Pattern5x471.core
#check Pack104.Pattern5x471.tested0
#print axioms Pack104.Pattern5x471.tested0
#check Pack104.Pattern5x471.verified
#print axioms Pack104.Pattern5x471.verified
#check Pack104.Pattern5x328.core
#print axioms Pack104.Pattern5x328.core
#check Pack104.Pattern5x328.tested0
#print axioms Pack104.Pattern5x328.tested0
#check Pack104.Pattern5x328.verified
#print axioms Pack104.Pattern5x328.verified
#check Pack104.Pattern5x091.core
#print axioms Pack104.Pattern5x091.core
#check Pack104.Pattern5x091.tested0
#print axioms Pack104.Pattern5x091.tested0
#check Pack104.Pattern5x091.tested1
#print axioms Pack104.Pattern5x091.tested1
#check Pack104.Pattern5x091.verified
#print axioms Pack104.Pattern5x091.verified
#check Pack104.Pattern5x246.core
#print axioms Pack104.Pattern5x246.core
#check Pack104.Pattern5x246.tested0
#print axioms Pack104.Pattern5x246.tested0
#check Pack104.Pattern5x246.verified
#print axioms Pack104.Pattern5x246.verified
#check Pack104.Pattern5x054.core
#print axioms Pack104.Pattern5x054.core
#check Pack104.Pattern5x054.tested0
#print axioms Pack104.Pattern5x054.tested0
#check Pack104.Pattern5x054.tested1
#print axioms Pack104.Pattern5x054.tested1
#check Pack104.Pattern5x054.verified
#print axioms Pack104.Pattern5x054.verified
#check Pack104.Pattern5x261.core
#print axioms Pack104.Pattern5x261.core
#check Pack104.Pattern5x261.tested0
#print axioms Pack104.Pattern5x261.tested0
#check Pack104.Pattern5x261.verified
#print axioms Pack104.Pattern5x261.verified
#check Pack104.Pattern5x131.core
#print axioms Pack104.Pattern5x131.core
#check Pack104.Pattern5x131.tested0
#print axioms Pack104.Pattern5x131.tested0
#check Pack104.Pattern5x131.tested1
#print axioms Pack104.Pattern5x131.tested1
#check Pack104.Pattern5x131.verified
#print axioms Pack104.Pattern5x131.verified
#check Pack104.Pattern5x215.core
#print axioms Pack104.Pattern5x215.core
#check Pack104.Pattern5x215.tested0
#print axioms Pack104.Pattern5x215.tested0
#check Pack104.Pattern5x215.verified
#print axioms Pack104.Pattern5x215.verified
#check Pack104.Pattern5x263.core
#print axioms Pack104.Pattern5x263.core
#check Pack104.Pattern5x263.tested0
#print axioms Pack104.Pattern5x263.tested0
#check Pack104.Pattern5x263.verified
#print axioms Pack104.Pattern5x263.verified
#check Pack104.Pattern5x118.core
#print axioms Pack104.Pattern5x118.core
#check Pack104.Pattern5x118.tested0
#print axioms Pack104.Pattern5x118.tested0
#check Pack104.Pattern5x118.tested1
#print axioms Pack104.Pattern5x118.tested1
#check Pack104.Pattern5x118.verified
#print axioms Pack104.Pattern5x118.verified
#check Pack104.LedgerC14.proved
#print axioms Pack104.LedgerC14.proved
#check Pack104.LedgerC14.verified
#print axioms Pack104.LedgerC14.verified
#check Pack104.Pattern5x716.core
#print axioms Pack104.Pattern5x716.core
#check Pack104.Pattern5x716.tested0
#print axioms Pack104.Pattern5x716.tested0
#check Pack104.Pattern5x716.verified
#print axioms Pack104.Pattern5x716.verified
#check Pack104.Pattern5x043.core
#print axioms Pack104.Pattern5x043.core
#check Pack104.Pattern5x043.tested0
#print axioms Pack104.Pattern5x043.tested0
#check Pack104.Pattern5x043.tested1
#print axioms Pack104.Pattern5x043.tested1
#check Pack104.Pattern5x043.verified
#print axioms Pack104.Pattern5x043.verified
#check Pack104.Pattern5x251.core
#print axioms Pack104.Pattern5x251.core
#check Pack104.Pattern5x251.tested0
#print axioms Pack104.Pattern5x251.tested0
#check Pack104.Pattern5x251.verified
#print axioms Pack104.Pattern5x251.verified
#check Pack104.Pattern5x310.core
#print axioms Pack104.Pattern5x310.core
#check Pack104.Pattern5x310.tested0
#print axioms Pack104.Pattern5x310.tested0
#check Pack104.Pattern5x310.verified
#print axioms Pack104.Pattern5x310.verified
#check Pack104.Pattern5x478.core
#print axioms Pack104.Pattern5x478.core
#check Pack104.Pattern5x478.tested0
#print axioms Pack104.Pattern5x478.tested0
#check Pack104.Pattern5x478.verified
#print axioms Pack104.Pattern5x478.verified
#check Pack104.Pattern5x058.core
#print axioms Pack104.Pattern5x058.core
#check Pack104.Pattern5x058.tested0
#print axioms Pack104.Pattern5x058.tested0
#check Pack104.Pattern5x058.tested1
#print axioms Pack104.Pattern5x058.tested1
#check Pack104.Pattern5x058.verified
#print axioms Pack104.Pattern5x058.verified
#check Pack104.Pattern5x079.core
#print axioms Pack104.Pattern5x079.core
#check Pack104.Pattern5x079.tested0
#print axioms Pack104.Pattern5x079.tested0
#check Pack104.Pattern5x079.tested1
#print axioms Pack104.Pattern5x079.tested1
#check Pack104.Pattern5x079.verified
#print axioms Pack104.Pattern5x079.verified
#check Pack104.LedgerC15.proved
#print axioms Pack104.LedgerC15.proved
#check Pack104.LedgerC15.verified
#print axioms Pack104.LedgerC15.verified
#check Pack104.FiveEight.verified
#print axioms Pack104.FiveEight.verified
#check Pack104.FiveEight.size
#print axioms Pack104.FiveEight.size
#check Pack104.FiveEight.distinct
#print axioms Pack104.FiveEight.distinct
#check Pack104.FullRecords.verified
#print axioms Pack104.FullRecords.verified
#check Pack104.FullRecords.size
#print axioms Pack104.FullRecords.size
#check Pack104.FullRecords.distinct
#print axioms Pack104.FullRecords.distinct
#check Pack104.Known7.exact0
#print axioms Pack104.Known7.exact0
#check Pack104.Known7.exact1
#print axioms Pack104.Known7.exact1
#check Pack104.Known7.exact2
#print axioms Pack104.Known7.exact2
#check Pack104.Known7.exact3
#print axioms Pack104.Known7.exact3
#check Pack104.Known7.verified
#print axioms Pack104.Known7.verified
#check Pack104.Known8.exact0
#print axioms Pack104.Known8.exact0
#check Pack104.Known8.exact1
#print axioms Pack104.Known8.exact1
#check Pack104.Known8.exact2
#print axioms Pack104.Known8.exact2
#check Pack104.Known8.exact3
#print axioms Pack104.Known8.exact3
#check Pack104.Known8.exact4
#print axioms Pack104.Known8.exact4
#check Pack104.Known8.exact5
#print axioms Pack104.Known8.exact5
#check Pack104.Known8.exact6
#print axioms Pack104.Known8.exact6
#check Pack104.Known8.exact7
#print axioms Pack104.Known8.exact7
#check Pack104.Known8.exact8
#print axioms Pack104.Known8.exact8
#check Pack104.Known8.exact9
#print axioms Pack104.Known8.exact9
#check Pack104.Known8.exact10
#print axioms Pack104.Known8.exact10
#check Pack104.Known8.exact11
#print axioms Pack104.Known8.exact11
#check Pack104.Known8.exact12
#print axioms Pack104.Known8.exact12
#check Pack104.Known8.exact13
#print axioms Pack104.Known8.exact13
#check Pack104.Known8.exact14
#print axioms Pack104.Known8.exact14
#check Pack104.Known8.exact15
#print axioms Pack104.Known8.exact15
#check Pack104.Known8.exact16
#print axioms Pack104.Known8.exact16
#check Pack104.Known8.exact17
#print axioms Pack104.Known8.exact17
#check Pack104.Known8.exact18
#print axioms Pack104.Known8.exact18
#check Pack104.Known8.exact19
#print axioms Pack104.Known8.exact19
#check Pack104.Known8.exact20
#print axioms Pack104.Known8.exact20
#check Pack104.Known8.exact21
#print axioms Pack104.Known8.exact21
#check Pack104.Known8.exact22
#print axioms Pack104.Known8.exact22
#check Pack104.Known8.exact23
#print axioms Pack104.Known8.exact23
#check Pack104.Known8.verified
#print axioms Pack104.Known8.verified
#check Pack104.ExtraRecords.exact0
#print axioms Pack104.ExtraRecords.exact0
#check Pack104.ExtraRecords.verified
#print axioms Pack104.ExtraRecords.verified
#check Pack104.safer
#print axioms Pack104.safer
#check Pack104.excludeLeaf
#print axioms Pack104.excludeLeaf
#check Pack104.excludeTree
#print axioms Pack104.excludeTree
#check Pack104.excludeTrace
#print axioms Pack104.excludeTrace
#check Pack104.bankSafe
#print axioms Pack104.bankSafe
#check Pack104.linked
#print axioms Pack104.linked
#check Pack104.strictSafe
#print axioms Pack104.strictSafe
#check Pack104.literal
#print axioms Pack104.literal
#check Pack104.passItem
#print axioms Pack104.passItem
#check Pack104.passRow
#print axioms Pack104.passRow
#check Pack104.passCatalog
#print axioms Pack104.passCatalog
#check Pack104.passOrder
#print axioms Pack104.passOrder
#check Pack104.passRemaining
#print axioms Pack104.passRemaining
#check Pack104.both
#print axioms Pack104.both
#check Pack104.oldRule
#print axioms Pack104.oldRule
#check Pack104.supplement
#print axioms Pack104.supplement
#check Pack104.recognized
#print axioms Pack104.recognized
#check Pack104.ready
#print axioms Pack104.ready
#check Pack104.coveredBy
#print axioms Pack104.coveredBy
#check Pack104.findKey
#print axioms Pack104.findKey
#check Pack104.lookupExists
#print axioms Pack104.lookupExists
#check Pack104.Residue7.exact0
#print axioms Pack104.Residue7.exact0
#check Pack104.Residue7.verified
#print axioms Pack104.Residue7.verified
#check Pack104.shortProof
#print axioms Pack104.shortProof
#check Pack104.fresh7
#print axioms Pack104.fresh7
#check Pack104.sevenReady
#print axioms Pack104.sevenReady
#check Pack104.seven
#print axioms Pack104.seven
#check Pack104.Residue8.exact0
#print axioms Pack104.Residue8.exact0
#check Pack104.Residue8.exact1
#print axioms Pack104.Residue8.exact1
#check Pack104.Residue8.exact2
#print axioms Pack104.Residue8.exact2
#check Pack104.Residue8.exact3
#print axioms Pack104.Residue8.exact3
#check Pack104.Residue8.exact4
#print axioms Pack104.Residue8.exact4
#check Pack104.Residue8.exact5
#print axioms Pack104.Residue8.exact5
#check Pack104.Residue8.exact6
#print axioms Pack104.Residue8.exact6
#check Pack104.Residue8.exact7
#print axioms Pack104.Residue8.exact7
#check Pack104.Residue8.exact8
#print axioms Pack104.Residue8.exact8
#check Pack104.Residue8.exact9
#print axioms Pack104.Residue8.exact9
#check Pack104.Residue8.exact10
#print axioms Pack104.Residue8.exact10
#check Pack104.Residue8.exact11
#print axioms Pack104.Residue8.exact11
#check Pack104.Residue8.exact12
#print axioms Pack104.Residue8.exact12
#check Pack104.Residue8.exact13
#print axioms Pack104.Residue8.exact13
#check Pack104.Residue8.exact14
#print axioms Pack104.Residue8.exact14
#check Pack104.Residue8.exact15
#print axioms Pack104.Residue8.exact15
#check Pack104.Residue8.exact16
#print axioms Pack104.Residue8.exact16
#check Pack104.Residue8.exact17
#print axioms Pack104.Residue8.exact17
#check Pack104.Residue8.exact18
#print axioms Pack104.Residue8.exact18
#check Pack104.Residue8.exact19
#print axioms Pack104.Residue8.exact19
#check Pack104.Residue8.exact20
#print axioms Pack104.Residue8.exact20
#check Pack104.Residue8.exact21
#print axioms Pack104.Residue8.exact21
#check Pack104.Residue8.exact22
#print axioms Pack104.Residue8.exact22
#check Pack104.Residue8.exact23
#print axioms Pack104.Residue8.exact23
#check Pack104.Residue8.exact24
#print axioms Pack104.Residue8.exact24
#check Pack104.Residue8.verified
#print axioms Pack104.Residue8.verified
#check Pack104.resolved
#print axioms Pack104.resolved
#check Pack104.demand7
#print axioms Pack104.demand7
#check Pack104.demand8
#print axioms Pack104.demand8
#check Pack104.allDemand
#print axioms Pack104.allDemand
#check Pack104.classified
#print axioms Pack104.classified
#check Pack104.exactRequests
#print axioms Pack104.exactRequests
#check Pack104.installKeys
#print axioms Pack104.installKeys
#check Pack104.covered7
#print axioms Pack104.covered7
#check Pack104.remainingIff
#print axioms Pack104.remainingIff
#check Pack104.exactly7
#print axioms Pack104.exactly7
#check Pack104.SignedInput00.verified
#print axioms Pack104.SignedInput00.verified
#check Pack104.SignedInput01.verified
#print axioms Pack104.SignedInput01.verified
#check Pack104.SignedInput02.verified
#print axioms Pack104.SignedInput02.verified
#check Pack104.SignedInput03.verified
#print axioms Pack104.SignedInput03.verified
#check Pack104.SignedInput04.verified
#print axioms Pack104.SignedInput04.verified
#check Pack104.SignedInput05.verified
#print axioms Pack104.SignedInput05.verified
#check Pack104.SignedInput06.verified
#print axioms Pack104.SignedInput06.verified
#check Pack104.SignedInput07.verified
#print axioms Pack104.SignedInput07.verified
#check Pack104.SignedInput08.verified
#print axioms Pack104.SignedInput08.verified
#check Pack104.SignedInput09.verified
#print axioms Pack104.SignedInput09.verified
#check Pack104.SignedInput10.verified
#print axioms Pack104.SignedInput10.verified
#check Pack104.SignedInput11.verified
#print axioms Pack104.SignedInput11.verified
#check Pack104.SignedInput12.verified
#print axioms Pack104.SignedInput12.verified
#check Pack104.SignedInput13.verified
#print axioms Pack104.SignedInput13.verified
#check Pack104.SignedInput14.verified
#print axioms Pack104.SignedInput14.verified
#check Pack104.SignedInput15.verified
#print axioms Pack104.SignedInput15.verified
#check Pack104.SignedInput16.verified
#print axioms Pack104.SignedInput16.verified
#check Pack104.SignedInput17.verified
#print axioms Pack104.SignedInput17.verified
#check Pack104.SignedInput18.verified
#print axioms Pack104.SignedInput18.verified
#check Pack104.SignedInput19.verified
#print axioms Pack104.SignedInput19.verified
#check Pack104.SignedInput20.verified
#print axioms Pack104.SignedInput20.verified
#check Pack104.SignedInput21.verified
#print axioms Pack104.SignedInput21.verified
#check Pack104.SignedInput22.verified
#print axioms Pack104.SignedInput22.verified
#check Pack104.SignedInput23.verified
#print axioms Pack104.SignedInput23.verified
#check Pack104.SignedInput24.verified
#print axioms Pack104.SignedInput24.verified
#check Pack104.SignedInput25.verified
#print axioms Pack104.SignedInput25.verified
#check Pack104.SignedInput26.verified
#print axioms Pack104.SignedInput26.verified
#check Pack104.SignedInput27.verified
#print axioms Pack104.SignedInput27.verified
#check Pack104.SignedInput28.verified
#print axioms Pack104.SignedInput28.verified
#check Pack104.SignedInput29.verified
#print axioms Pack104.SignedInput29.verified
#check Pack104.SignedTables.proved
#print axioms Pack104.SignedTables.proved
#check Pack104.SignedTables.total
#print axioms Pack104.SignedTables.total
#check Pack104.SignedTables.distinct
#print axioms Pack104.SignedTables.distinct
#check Pack104.SignedTables.verified
#print axioms Pack104.SignedTables.verified
#check Pack104.fresh8
#print axioms Pack104.fresh8
#check Pack104.distinctResidues
#print axioms Pack104.distinctResidues
#check Pack104.outstanding
#print axioms Pack104.outstanding
#check Pack104.available
#print axioms Pack104.available
#check Pack104.archiveBreakdown
#print axioms Pack104.archiveBreakdown
#check Pack104.usedArchive
#print axioms Pack104.usedArchive
#check Pack104.knownAvailable
#print axioms Pack104.knownAvailable
#check Pack104.covered8
#print axioms Pack104.covered8
#check Pack104.exactly8
#print axioms Pack104.exactly8
#check Pack104.exactBank
#print axioms Pack104.exactBank
#check Pack104.eightReady
#print axioms Pack104.eightReady
#check Pack104.eight
#print axioms Pack104.eight
#check Pack104.minimum
#print axioms Pack104.minimum
#check Pack104.original
#print axioms Pack104.original
#check Pack104.restOk
#print axioms Pack104.restOk
#check Pack104.pointwise
#print axioms Pack104.pointwise
#check Pack104.unchangedBank
#print axioms Pack104.unchangedBank
