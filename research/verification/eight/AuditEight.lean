import WindowTask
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
    if #[`Swift000,`Swift001,`Swift002,`Swift003,`Swift004,`Swift005,`Swift006,`Swift007,`Swift008,`PieceSwift00,`Swift009,`Swift010,`Swift011,`Swift012,`Swift013,`Swift014,`Swift015,`Swift016,`Swift017,`PieceSwift01,`Swift018,`PieceSwift02,`BookSwift,`Clear000,`Clear001,`Clear002,`Clear003,`Clear004,`Clear005,`Clear006,`Clear007,`Clear008,`PieceClear00,`Clear009,`Clear010,`Clear011,`Clear012,`Clear013,`Clear014,`Clear015,`PieceClear01,`BookClear,`Paired000,`Paired001,`Paired002,`Paired003,`Paired004,`Paired005,`Paired006,`Paired007,`Paired008,`PiecePaired00,`Paired009,`Paired010,`Paired011,`Paired012,`Paired013,`Paired014,`Paired015,`Paired016,`Paired017,`PiecePaired01,`Paired018,`Paired019,`Paired020,`Paired021,`Paired022,`Paired023,`Paired024,`Paired025,`Paired026,`PiecePaired02,`Paired027,`Paired028,`Paired029,`Paired030,`Paired031,`Paired032,`Paired033,`Paired034,`Paired035,`PiecePaired03,`Paired036,`Paired037,`Paired038,`Paired039,`Paired040,`Paired041,`Paired042,`Paired043,`Paired044,`PiecePaired04,`Paired045,`Paired046,`Paired047,`Paired048,`Paired049,`Paired050,`Paired051,`Paired052,`Paired053,`PiecePaired05,`Paired054,`Paired055,`Paired056,`Paired057,`Paired058,`Paired059,`Paired060,`Paired061,`Paired062,`PiecePaired06,`Paired063,`Paired064,`Paired065,`Paired066,`Paired067,`Paired068,`Paired069,`Paired070,`Paired071,`PiecePaired07,`Paired072,`Paired073,`Paired074,`Paired075,`Paired076,`Paired077,`Paired078,`Paired079,`Paired080,`PiecePaired08,`Paired081,`Paired082,`Paired083,`Paired084,`Paired085,`Paired086,`Paired087,`Paired088,`Paired089,`PiecePaired09,`Paired090,`PiecePaired10,`BookPaired,`Single15159,`Single15195,`Single15165,`Single10115,`Single11051,`Single10118,`Single15568,`Single11054,`Single15540,`PieceSingle00,`Single9933,`Single10954,`Single11573,`Single9849,`Single10915,`Single10715,`Single10593,`Single10714,`Single10592,`PieceSingle01,`Single10760,`Single10750,`Single9850,`Single10916,`Single9921,`Single10944,`Single9928,`Single10949,`Single9890,`PieceSingle02,`Single10713,`Single10591,`Single10102,`Single11040,`Single15277,`Single9852,`Single10918,`Single9927,`Single10948,`PieceSingle03,`Single15155,`Single9930,`Single10951,`PieceSingle04,`BookSingle,`Arch000,`Arch001,`Arch002,`Arch003,`Arch004,`Arch005,`Arch006,`Arch007,`Arch008,`PieceArch00,`Arch009,`Arch010,`Arch011,`Arch012,`Arch013,`Arch014,`Arch015,`Arch016,`Arch017,`PieceArch01,`Arch018,`Arch019,`Arch020,`Arch021,`Arch022,`Arch023,`Arch024,`Arch025,`Arch026,`PieceArch02,`Arch027,`Arch028,`Arch029,`Arch030,`Arch031,`Arch032,`Arch033,`Arch034,`Arch035,`PieceArch03,`Arch036,`Arch037,`Arch038,`Arch039,`Arch040,`Arch041,`PieceArch04,`BookArch,`Lift000,`Lift001,`Lift002,`Lift003,`Lift004,`Lift005,`Lift006,`Lift007,`Lift008,`PieceLift00,`Lift009,`Lift010,`Lift011,`Lift012,`Lift013,`Lift014,`Lift015,`Lift016,`Lift017,`PieceLift01,`Lift018,`Lift019,`Lift020,`Lift021,`Lift022,`Lift023,`Lift024,`Lift025,`PieceLift02,`BookLift,`Hard000,`Hard001,`Hard002,`Hard003,`Hard004,`Hard005,`Hard006,`Hard007,`Hard008,`PieceHard00,`Hard009,`Hard010,`Hard011,`Hard012,`Hard013,`Hard014,`Hard015,`Hard016,`Hard017,`PieceHard01,`BookHard,`Extra000,`Extra001,`Extra002,`Extra003,`Extra004,`Extra005,`Extra006,`Extra007,`Extra008,`PieceExtra00,`Extra009,`Extra010,`Extra011,`Extra012,`Extra013,`Extra014,`Extra015,`Extra016,`Extra017,`PieceExtra01,`Extra018,`Extra019,`Extra020,`Extra021,`Extra022,`Extra023,`Extra024,`Extra025,`Extra026,`PieceExtra02,`Extra027,`Extra028,`Extra029,`Extra030,`Extra031,`Extra032,`Extra033,`Extra034,`Extra035,`PieceExtra03,`Extra036,`Extra037,`Extra038,`Extra039,`Extra040,`Extra041,`Extra042,`Extra043,`Extra044,`PieceExtra04,`Extra045,`Extra046,`Extra047,`Extra048,`Extra049,`Extra050,`Extra051,`Extra052,`Extra053,`PieceExtra05,`Extra054,`Extra055,`Extra056,`Extra057,`Extra058,`Extra059,`Extra060,`Extra061,`Extra062,`PieceExtra06,`Extra063,`Extra064,`Extra065,`Extra066,`Extra067,`PieceExtra07,`BookExtra,`Light000,`Light001,`Light002,`Light003,`Light004,`Light005,`Light006,`Light007,`Light008,`PieceLight00,`Light009,`Light010,`Light011,`Light012,`Light013,`Light014,`Light015,`Light016,`Light017,`PieceLight01,`Light018,`Light019,`Light020,`Light021,`Light022,`Light023,`Light024,`Light025,`Light026,`PieceLight02,`Light027,`Light028,`Light029,`Light030,`Light031,`Light032,`Light033,`Light034,`Light035,`PieceLight03,`Light036,`Light037,`Light038,`Light039,`Light040,`Light041,`Light042,`Light043,`Light044,`PieceLight04,`Light045,`Light046,`Light047,`Light048,`Light049,`Light050,`Light051,`Light052,`Light053,`PieceLight05,`Light054,`Light055,`Light056,`Light057,`Light058,`Light059,`Light060,`Light061,`Light062,`PieceLight06,`Light063,`Light064,`Light065,`Light066,`Light067,`Light068,`Light069,`Light070,`Light071,`PieceLight07,`Light072,`Light073,`Light074,`Light075,`Light076,`Light077,`Light078,`Light079,`PieceLight08,`BookLight,`Triple000,`Triple001,`Triple002,`Triple003,`Triple004,`Triple005,`Triple006,`Triple007,`Triple008,`PieceTriple00,`Triple009,`Triple010,`Triple011,`Triple012,`Triple013,`Triple014,`Triple015,`Triple016,`Triple017,`PieceTriple01,`Triple018,`Triple019,`Triple020,`Triple021,`Triple022,`Triple023,`Triple024,`Triple025,`Triple026,`PieceTriple02,`Triple027,`Triple028,`Triple029,`Triple030,`Triple031,`Triple032,`Triple033,`Triple034,`Triple035,`PieceTriple03,`Triple036,`Triple037,`Triple038,`Triple039,`Triple040,`Triple041,`Triple042,`Triple043,`Triple044,`PieceTriple04,`Triple045,`Triple046,`Triple047,`Triple048,`Triple049,`Triple050,`Triple051,`Triple052,`Triple053,`PieceTriple05,`Triple054,`Triple055,`Triple056,`Triple057,`Triple058,`Triple059,`Triple060,`Triple061,`Triple062,`PieceTriple06,`Triple063,`Triple064,`Triple065,`Triple066,`Triple067,`Triple068,`Triple069,`Triple070,`Triple071,`PieceTriple07,`Triple072,`Triple073,`Triple074,`Triple075,`Triple076,`Triple077,`Triple078,`Triple079,`Triple080,`PieceTriple08,`Triple081,`Triple082,`Triple083,`PieceTriple09,`BookTriple,`Surge000,`Surge001,`Surge002,`Surge003,`Surge004,`Surge005,`Surge006,`Surge007,`Surge008,`PieceSurge00,`Surge009,`Surge010,`Surge011,`Surge012,`Surge013,`Surge014,`Surge015,`Surge016,`Surge017,`PieceSurge01,`Surge018,`Surge019,`Surge020,`Surge021,`Surge022,`Surge023,`Surge024,`Surge025,`Surge026,`PieceSurge02,`Surge027,`Surge028,`Surge029,`Surge030,`Surge031,`Surge032,`Surge033,`Surge034,`Surge035,`PieceSurge03,`Surge036,`Surge037,`Surge038,`Surge039,`Surge040,`Surge041,`Surge042,`Surge043,`Surge044,`PieceSurge04,`Surge045,`Surge046,`Surge047,`Surge048,`Surge049,`Surge050,`Surge051,`Surge052,`Surge053,`PieceSurge05,`Surge054,`Surge055,`Surge056,`Surge057,`Surge058,`Surge059,`Surge060,`Surge061,`Surge062,`PieceSurge06,`Surge063,`Surge064,`Surge065,`Surge066,`Surge067,`Surge068,`Surge069,`Surge070,`Surge071,`PieceSurge07,`Surge072,`Surge073,`Surge074,`Surge075,`Surge076,`Surge077,`Surge078,`Surge079,`Surge080,`PieceSurge08,`Surge081,`Surge082,`Surge083,`Surge084,`Surge085,`Surge086,`Surge087,`Surge088,`Surge089,`PieceSurge09,`Surge090,`Surge091,`Surge092,`Surge093,`Surge094,`Surge095,`Surge096,`Surge097,`Surge098,`PieceSurge10,`Surge099,`PieceSurge11,`BookSurge,`NewEight,`CombinedRows,`StillEight,`WindowDomain,`TicketKeys,`MaskedSafety,`RouteSafety,`MostUsed,`RegionKeys,`Matched000,`Matched001,`Matched002,`Matched003,`Matched004,`Matched005,`Matched006,`Matched007,`Matched008,`Matched009,`Matched010,`Matched011,`Matched012,`Matched013,`MatchedRows,`WindowTask].contains name then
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
  unless modules == 689 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => #[`Swift000,`Swift001,`Swift002,`Swift003,`Swift004,`Swift005,`Swift006,`Swift007,`Swift008,`PieceSwift00,`Swift009,`Swift010,`Swift011,`Swift012,`Swift013,`Swift014,`Swift015,`Swift016,`Swift017,`PieceSwift01,`Swift018,`PieceSwift02,`BookSwift,`Clear000,`Clear001,`Clear002,`Clear003,`Clear004,`Clear005,`Clear006,`Clear007,`Clear008,`PieceClear00,`Clear009,`Clear010,`Clear011,`Clear012,`Clear013,`Clear014,`Clear015,`PieceClear01,`BookClear,`Paired000,`Paired001,`Paired002,`Paired003,`Paired004,`Paired005,`Paired006,`Paired007,`Paired008,`PiecePaired00,`Paired009,`Paired010,`Paired011,`Paired012,`Paired013,`Paired014,`Paired015,`Paired016,`Paired017,`PiecePaired01,`Paired018,`Paired019,`Paired020,`Paired021,`Paired022,`Paired023,`Paired024,`Paired025,`Paired026,`PiecePaired02,`Paired027,`Paired028,`Paired029,`Paired030,`Paired031,`Paired032,`Paired033,`Paired034,`Paired035,`PiecePaired03,`Paired036,`Paired037,`Paired038,`Paired039,`Paired040,`Paired041,`Paired042,`Paired043,`Paired044,`PiecePaired04,`Paired045,`Paired046,`Paired047,`Paired048,`Paired049,`Paired050,`Paired051,`Paired052,`Paired053,`PiecePaired05,`Paired054,`Paired055,`Paired056,`Paired057,`Paired058,`Paired059,`Paired060,`Paired061,`Paired062,`PiecePaired06,`Paired063,`Paired064,`Paired065,`Paired066,`Paired067,`Paired068,`Paired069,`Paired070,`Paired071,`PiecePaired07,`Paired072,`Paired073,`Paired074,`Paired075,`Paired076,`Paired077,`Paired078,`Paired079,`Paired080,`PiecePaired08,`Paired081,`Paired082,`Paired083,`Paired084,`Paired085,`Paired086,`Paired087,`Paired088,`Paired089,`PiecePaired09,`Paired090,`PiecePaired10,`BookPaired,`Single15159,`Single15195,`Single15165,`Single10115,`Single11051,`Single10118,`Single15568,`Single11054,`Single15540,`PieceSingle00,`Single9933,`Single10954,`Single11573,`Single9849,`Single10915,`Single10715,`Single10593,`Single10714,`Single10592,`PieceSingle01,`Single10760,`Single10750,`Single9850,`Single10916,`Single9921,`Single10944,`Single9928,`Single10949,`Single9890,`PieceSingle02,`Single10713,`Single10591,`Single10102,`Single11040,`Single15277,`Single9852,`Single10918,`Single9927,`Single10948,`PieceSingle03,`Single15155,`Single9930,`Single10951,`PieceSingle04,`BookSingle,`Arch000,`Arch001,`Arch002,`Arch003,`Arch004,`Arch005,`Arch006,`Arch007,`Arch008,`PieceArch00,`Arch009,`Arch010,`Arch011,`Arch012,`Arch013,`Arch014,`Arch015,`Arch016,`Arch017,`PieceArch01,`Arch018,`Arch019,`Arch020,`Arch021,`Arch022,`Arch023,`Arch024,`Arch025,`Arch026,`PieceArch02,`Arch027,`Arch028,`Arch029,`Arch030,`Arch031,`Arch032,`Arch033,`Arch034,`Arch035,`PieceArch03,`Arch036,`Arch037,`Arch038,`Arch039,`Arch040,`Arch041,`PieceArch04,`BookArch,`Lift000,`Lift001,`Lift002,`Lift003,`Lift004,`Lift005,`Lift006,`Lift007,`Lift008,`PieceLift00,`Lift009,`Lift010,`Lift011,`Lift012,`Lift013,`Lift014,`Lift015,`Lift016,`Lift017,`PieceLift01,`Lift018,`Lift019,`Lift020,`Lift021,`Lift022,`Lift023,`Lift024,`Lift025,`PieceLift02,`BookLift,`Hard000,`Hard001,`Hard002,`Hard003,`Hard004,`Hard005,`Hard006,`Hard007,`Hard008,`PieceHard00,`Hard009,`Hard010,`Hard011,`Hard012,`Hard013,`Hard014,`Hard015,`Hard016,`Hard017,`PieceHard01,`BookHard,`Extra000,`Extra001,`Extra002,`Extra003,`Extra004,`Extra005,`Extra006,`Extra007,`Extra008,`PieceExtra00,`Extra009,`Extra010,`Extra011,`Extra012,`Extra013,`Extra014,`Extra015,`Extra016,`Extra017,`PieceExtra01,`Extra018,`Extra019,`Extra020,`Extra021,`Extra022,`Extra023,`Extra024,`Extra025,`Extra026,`PieceExtra02,`Extra027,`Extra028,`Extra029,`Extra030,`Extra031,`Extra032,`Extra033,`Extra034,`Extra035,`PieceExtra03,`Extra036,`Extra037,`Extra038,`Extra039,`Extra040,`Extra041,`Extra042,`Extra043,`Extra044,`PieceExtra04,`Extra045,`Extra046,`Extra047,`Extra048,`Extra049,`Extra050,`Extra051,`Extra052,`Extra053,`PieceExtra05,`Extra054,`Extra055,`Extra056,`Extra057,`Extra058,`Extra059,`Extra060,`Extra061,`Extra062,`PieceExtra06,`Extra063,`Extra064,`Extra065,`Extra066,`Extra067,`PieceExtra07,`BookExtra,`Light000,`Light001,`Light002,`Light003,`Light004,`Light005,`Light006,`Light007,`Light008,`PieceLight00,`Light009,`Light010,`Light011,`Light012,`Light013,`Light014,`Light015,`Light016,`Light017,`PieceLight01,`Light018,`Light019,`Light020,`Light021,`Light022,`Light023,`Light024,`Light025,`Light026,`PieceLight02,`Light027,`Light028,`Light029,`Light030,`Light031,`Light032,`Light033,`Light034,`Light035,`PieceLight03,`Light036,`Light037,`Light038,`Light039,`Light040,`Light041,`Light042,`Light043,`Light044,`PieceLight04,`Light045,`Light046,`Light047,`Light048,`Light049,`Light050,`Light051,`Light052,`Light053,`PieceLight05,`Light054,`Light055,`Light056,`Light057,`Light058,`Light059,`Light060,`Light061,`Light062,`PieceLight06,`Light063,`Light064,`Light065,`Light066,`Light067,`Light068,`Light069,`Light070,`Light071,`PieceLight07,`Light072,`Light073,`Light074,`Light075,`Light076,`Light077,`Light078,`Light079,`PieceLight08,`BookLight,`Triple000,`Triple001,`Triple002,`Triple003,`Triple004,`Triple005,`Triple006,`Triple007,`Triple008,`PieceTriple00,`Triple009,`Triple010,`Triple011,`Triple012,`Triple013,`Triple014,`Triple015,`Triple016,`Triple017,`PieceTriple01,`Triple018,`Triple019,`Triple020,`Triple021,`Triple022,`Triple023,`Triple024,`Triple025,`Triple026,`PieceTriple02,`Triple027,`Triple028,`Triple029,`Triple030,`Triple031,`Triple032,`Triple033,`Triple034,`Triple035,`PieceTriple03,`Triple036,`Triple037,`Triple038,`Triple039,`Triple040,`Triple041,`Triple042,`Triple043,`Triple044,`PieceTriple04,`Triple045,`Triple046,`Triple047,`Triple048,`Triple049,`Triple050,`Triple051,`Triple052,`Triple053,`PieceTriple05,`Triple054,`Triple055,`Triple056,`Triple057,`Triple058,`Triple059,`Triple060,`Triple061,`Triple062,`PieceTriple06,`Triple063,`Triple064,`Triple065,`Triple066,`Triple067,`Triple068,`Triple069,`Triple070,`Triple071,`PieceTriple07,`Triple072,`Triple073,`Triple074,`Triple075,`Triple076,`Triple077,`Triple078,`Triple079,`Triple080,`PieceTriple08,`Triple081,`Triple082,`Triple083,`PieceTriple09,`BookTriple,`Surge000,`Surge001,`Surge002,`Surge003,`Surge004,`Surge005,`Surge006,`Surge007,`Surge008,`PieceSurge00,`Surge009,`Surge010,`Surge011,`Surge012,`Surge013,`Surge014,`Surge015,`Surge016,`Surge017,`PieceSurge01,`Surge018,`Surge019,`Surge020,`Surge021,`Surge022,`Surge023,`Surge024,`Surge025,`Surge026,`PieceSurge02,`Surge027,`Surge028,`Surge029,`Surge030,`Surge031,`Surge032,`Surge033,`Surge034,`Surge035,`PieceSurge03,`Surge036,`Surge037,`Surge038,`Surge039,`Surge040,`Surge041,`Surge042,`Surge043,`Surge044,`PieceSurge04,`Surge045,`Surge046,`Surge047,`Surge048,`Surge049,`Surge050,`Surge051,`Surge052,`Surge053,`PieceSurge05,`Surge054,`Surge055,`Surge056,`Surge057,`Surge058,`Surge059,`Surge060,`Surge061,`Surge062,`PieceSurge06,`Surge063,`Surge064,`Surge065,`Surge066,`Surge067,`Surge068,`Surge069,`Surge070,`Surge071,`PieceSurge07,`Surge072,`Surge073,`Surge074,`Surge075,`Surge076,`Surge077,`Surge078,`Surge079,`Surge080,`PieceSurge08,`Surge081,`Surge082,`Surge083,`Surge084,`Surge085,`Surge086,`Surge087,`Surge088,`Surge089,`PieceSurge09,`Surge090,`Surge091,`Surge092,`Surge093,`Surge094,`Surge095,`Surge096,`Surge097,`Surge098,`PieceSurge10,`Surge099,`PieceSurge11,`BookSurge,`NewEight,`CombinedRows,`StillEight,`WindowDomain,`TicketKeys,`MaskedSafety,`RouteSafety,`MostUsed,`RegionKeys,`Matched000,`Matched001,`Matched002,`Matched003,`Matched004,`Matched005,`Matched006,`Matched007,`Matched008,`Matched009,`Matched010,`Matched011,`Matched012,`Matched013,`MatchedRows,`WindowTask].contains (env.header.moduleNames[i.toNat]!)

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
#eval followsBody `Filter106.minimum [`Filter106.byTrace,`Filter106.pendingOfBlocks,`Filter106.StillEight.verified,`Filter106.CombinedRows.verified,`Filter106.NewEight.verified,`Close105.LatestRows.verified,`Close105.compactCertified,`Close105.saved,`Close105.safe7,`L105.excludes,`Pack104.passOrder,`Pack104.family,`Pack104.registerOk,`Checks96.minimum,`Filter106.passPending,`Filter106.pendingIff,`Filter106.visited,`Filter106.perDisk,`Filter106.oneCatalog,`Filter106.justKeys,`Filter106.catalogIff,`Filter106.diskIff,`Filter106.rowsIff,`Filter106.singleIff,`Filter106.acceptsIff,`Filter106.walkIff,`Filter106.leafIff,`Pack104.passCatalog,`Pack104.Swift000.core0,`Pack104.Swift000.core1,`Pack104.Swift000.core2,`Pack104.Swift000.verified,`Pack104.Swift001.core0,`Pack104.Swift001.core1,`Pack104.Swift001.core2,`Pack104.Swift001.verified,`Pack104.Swift002.core0,`Pack104.Swift002.core1,`Pack104.Swift002.core2,`Pack104.Swift002.verified,`Pack104.Swift003.core0,`Pack104.Swift003.core1,`Pack104.Swift003.verified,`Pack104.Swift004.core0,`Pack104.Swift004.core1,`Pack104.Swift004.verified,`Pack104.Swift005.core0,`Pack104.Swift005.core1,`Pack104.Swift005.verified,`Pack104.Swift006.core0,`Pack104.Swift006.core1,`Pack104.Swift006.verified,`Pack104.Swift007.core0,`Pack104.Swift007.verified,`Pack104.Swift008.core0,`Pack104.Swift008.verified,`Filter106.PieceSwift00.verified,`Pack104.Swift009.core0,`Pack104.Swift009.verified,`Pack104.Swift010.core0,`Pack104.Swift010.verified,`Pack104.Swift011.core0,`Pack104.Swift011.verified,`Pack104.Swift012.core0,`Pack104.Swift012.verified,`Pack104.Swift013.core0,`Pack104.Swift013.verified,`Pack104.Swift014.core0,`Pack104.Swift014.verified,`Pack104.Swift015.core0,`Pack104.Swift015.verified,`Pack104.Swift016.core0,`Pack104.Swift016.verified,`Pack104.Swift017.core0,`Pack104.Swift017.verified,`Filter106.PieceSwift01.verified,`Pack104.Swift018.core0,`Pack104.Swift018.verified,`Filter106.PieceSwift02.verified,`Filter106.BookSwift.verified,`Pack104.Clear000.core0,`Pack104.Clear000.core1,`Pack104.Clear000.core2,`Pack104.Clear000.core3,`Pack104.Clear000.verified,`Pack104.Clear001.core0,`Pack104.Clear001.core1,`Pack104.Clear001.core2,`Pack104.Clear001.core3,`Pack104.Clear001.verified,`Pack104.Clear002.core0,`Pack104.Clear002.core1,`Pack104.Clear002.core2,`Pack104.Clear002.verified,`Pack104.Clear003.core0,`Pack104.Clear003.core1,`Pack104.Clear003.verified,`Pack104.Clear004.core0,`Pack104.Clear004.core1,`Pack104.Clear004.verified,`Pack104.Clear005.core0,`Pack104.Clear005.core1,`Pack104.Clear005.verified,`Pack104.Clear006.core0,`Pack104.Clear006.core1,`Pack104.Clear006.verified,`Pack104.Clear007.core0,`Pack104.Clear007.core1,`Pack104.Clear007.verified,`Pack104.Clear008.core0,`Pack104.Clear008.core1,`Pack104.Clear008.verified,`Filter106.PieceClear00.verified,`Pack104.Clear009.core0,`Pack104.Clear009.verified,`Pack104.Clear010.core0,`Pack104.Clear010.verified,`Pack104.Clear011.core0,`Pack104.Clear011.verified,`Pack104.Clear012.core0,`Pack104.Clear012.verified,`Pack104.Clear013.core0,`Pack104.Clear013.verified,`Pack104.Clear014.core0,`Pack104.Clear014.verified,`Pack104.Clear015.core0,`Pack104.Clear015.verified,`Filter106.PieceClear01.verified,`Filter106.BookClear.verified,`Pack104.Paired000.core0,`Pack104.Paired000.core1,`Pack104.Paired000.core2,`Pack104.Paired000.core3,`Pack104.Paired000.verified,`Pack104.Paired001.core0,`Pack104.Paired001.core1,`Pack104.Paired001.core2,`Pack104.Paired001.core3,`Pack104.Paired001.verified,`Pack104.Paired002.core0,`Pack104.Paired002.core1,`Pack104.Paired002.core2,`Pack104.Paired002.core3,`Pack104.Paired002.verified,`Pack104.Paired003.core0,`Pack104.Paired003.core1,`Pack104.Paired003.core2,`Pack104.Paired003.core3,`Pack104.Paired003.verified,`Pack104.Paired004.core0,`Pack104.Paired004.core1,`Pack104.Paired004.core2,`Pack104.Paired004.core3,`Pack104.Paired004.verified,`Pack104.Paired005.core0,`Pack104.Paired005.core1,`Pack104.Paired005.core2,`Pack104.Paired005.core3,`Pack104.Paired005.verified,`Pack104.Paired006.core0,`Pack104.Paired006.core1,`Pack104.Paired006.core2,`Pack104.Paired006.core3,`Pack104.Paired006.verified,`Pack104.Paired007.core0,`Pack104.Paired007.core1,`Pack104.Paired007.core2,`Pack104.Paired007.core3,`Pack104.Paired007.verified,`Pack104.Paired008.core0,`Pack104.Paired008.core1,`Pack104.Paired008.core2,`Pack104.Paired008.core3,`Pack104.Paired008.verified,`Filter106.PiecePaired00.verified,`Pack104.Paired009.core0,`Pack104.Paired009.core1,`Pack104.Paired009.core2,`Pack104.Paired009.core3,`Pack104.Paired009.verified,`Pack104.Paired010.core0,`Pack104.Paired010.core1,`Pack104.Paired010.core2,`Pack104.Paired010.verified,`Pack104.Paired011.core0,`Pack104.Paired011.core1,`Pack104.Paired011.core2,`Pack104.Paired011.verified,`Pack104.Paired012.core0,`Pack104.Paired012.core1,`Pack104.Paired012.core2,`Pack104.Paired012.verified,`Pack104.Paired013.core0,`Pack104.Paired013.core1,`Pack104.Paired013.core2,`Pack104.Paired013.verified,`Pack104.Paired014.core0,`Pack104.Paired014.core1,`Pack104.Paired014.core2,`Pack104.Paired014.verified,`Pack104.Paired015.core0,`Pack104.Paired015.core1,`Pack104.Paired015.core2,`Pack104.Paired015.verified,`Pack104.Paired016.core0,`Pack104.Paired016.core1,`Pack104.Paired016.core2,`Pack104.Paired016.verified,`Pack104.Paired017.core0,`Pack104.Paired017.core1,`Pack104.Paired017.core2,`Pack104.Paired017.verified,`Filter106.PiecePaired01.verified,`Pack104.Paired018.core0,`Pack104.Paired018.core1,`Pack104.Paired018.core2,`Pack104.Paired018.verified,`Pack104.Paired019.core0,`Pack104.Paired019.core1,`Pack104.Paired019.verified,`Pack104.Paired020.core0,`Pack104.Paired020.core1,`Pack104.Paired020.verified,`Pack104.Paired021.core0,`Pack104.Paired021.core1,`Pack104.Paired021.verified,`Pack104.Paired022.core0,`Pack104.Paired022.core1,`Pack104.Paired022.verified,`Pack104.Paired023.core0,`Pack104.Paired023.core1,`Pack104.Paired023.verified,`Pack104.Paired024.core0,`Pack104.Paired024.core1,`Pack104.Paired024.verified,`Pack104.Paired025.core0,`Pack104.Paired025.core1,`Pack104.Paired025.verified,`Pack104.Paired026.core0,`Pack104.Paired026.core1,`Pack104.Paired026.verified,`Filter106.PiecePaired02.verified,`Pack104.Paired027.core0,`Pack104.Paired027.core1,`Pack104.Paired027.verified,`Pack104.Paired028.core0,`Pack104.Paired028.core1,`Pack104.Paired028.verified,`Pack104.Paired029.core0,`Pack104.Paired029.core1,`Pack104.Paired029.verified,`Pack104.Paired030.core0,`Pack104.Paired030.core1,`Pack104.Paired030.verified,`Pack104.Paired031.core0,`Pack104.Paired031.core1,`Pack104.Paired031.verified,`Pack104.Paired032.core0,`Pack104.Paired032.core1,`Pack104.Paired032.verified,`Pack104.Paired033.core0,`Pack104.Paired033.core1,`Pack104.Paired033.verified,`Pack104.Paired034.core0,`Pack104.Paired034.core1,`Pack104.Paired034.verified,`Pack104.Paired035.core0,`Pack104.Paired035.core1,`Pack104.Paired035.verified,`Filter106.PiecePaired03.verified,`Pack104.Paired036.core0,`Pack104.Paired036.core1,`Pack104.Paired036.verified,`Pack104.Paired037.core0,`Pack104.Paired037.core1,`Pack104.Paired037.verified,`Pack104.Paired038.core0,`Pack104.Paired038.core1,`Pack104.Paired038.verified,`Pack104.Paired039.core0,`Pack104.Paired039.core1,`Pack104.Paired039.verified,`Pack104.Paired040.core0,`Pack104.Paired040.core1,`Pack104.Paired040.verified,`Pack104.Paired041.core0,`Pack104.Paired041.core1,`Pack104.Paired041.verified,`Pack104.Paired042.core0,`Pack104.Paired042.core1,`Pack104.Paired042.verified,`Pack104.Paired043.core0,`Pack104.Paired043.core1,`Pack104.Paired043.verified,`Pack104.Paired044.core0,`Pack104.Paired044.verified,`Filter106.PiecePaired04.verified,`Pack104.Paired045.core0,`Pack104.Paired045.verified,`Pack104.Paired046.core0,`Pack104.Paired046.verified,`Pack104.Paired047.core0,`Pack104.Paired047.verified,`Pack104.Paired048.core0,`Pack104.Paired048.verified,`Pack104.Paired049.core0,`Pack104.Paired049.verified,`Pack104.Paired050.core0,`Pack104.Paired050.verified,`Pack104.Paired051.core0,`Pack104.Paired051.verified,`Pack104.Paired052.core0,`Pack104.Paired052.verified,`Pack104.Paired053.core0,`Pack104.Paired053.verified,`Filter106.PiecePaired05.verified,`Pack104.Paired054.core0,`Pack104.Paired054.verified,`Pack104.Paired055.core0,`Pack104.Paired055.verified,`Pack104.Paired056.core0,`Pack104.Paired056.verified,`Pack104.Paired057.core0,`Pack104.Paired057.verified,`Pack104.Paired058.core0,`Pack104.Paired058.verified,`Pack104.Paired059.core0,`Pack104.Paired059.verified,`Pack104.Paired060.core0,`Pack104.Paired060.verified,`Pack104.Paired061.core0,`Pack104.Paired061.verified,`Pack104.Paired062.core0,`Pack104.Paired062.verified,`Filter106.PiecePaired06.verified,`Pack104.Paired063.core0,`Pack104.Paired063.verified,`Pack104.Paired064.core0,`Pack104.Paired064.verified,`Pack104.Paired065.core0,`Pack104.Paired065.verified,`Pack104.Paired066.core0,`Pack104.Paired066.verified,`Pack104.Paired067.core0,`Pack104.Paired067.verified,`Pack104.Paired068.core0,`Pack104.Paired068.verified,`Pack104.Paired069.core0,`Pack104.Paired069.verified,`Pack104.Paired070.core0,`Pack104.Paired070.verified,`Pack104.Paired071.core0,`Pack104.Paired071.verified,`Filter106.PiecePaired07.verified,`Pack104.Paired072.core0,`Pack104.Paired072.verified,`Pack104.Paired073.core0,`Pack104.Paired073.verified,`Pack104.Paired074.core0,`Pack104.Paired074.verified,`Pack104.Paired075.core0,`Pack104.Paired075.verified,`Pack104.Paired076.core0,`Pack104.Paired076.verified,`Pack104.Paired077.core0,`Pack104.Paired077.verified,`Pack104.Paired078.core0,`Pack104.Paired078.verified,`Pack104.Paired079.core0,`Pack104.Paired079.verified,`Pack104.Paired080.core0,`Pack104.Paired080.verified,`Filter106.PiecePaired08.verified,`Pack104.Paired081.core0,`Pack104.Paired081.verified,`Pack104.Paired082.core0,`Pack104.Paired082.verified,`Pack104.Paired083.core0,`Pack104.Paired083.verified,`Pack104.Paired084.core0,`Pack104.Paired084.verified,`Pack104.Paired085.core0,`Pack104.Paired085.verified,`Pack104.Paired086.core0,`Pack104.Paired086.verified,`Pack104.Paired087.core0,`Pack104.Paired087.verified,`Pack104.Paired088.core0,`Pack104.Paired088.verified,`Pack104.Paired089.core0,`Pack104.Paired089.verified,`Filter106.PiecePaired09.verified,`Pack104.Paired090.core0,`Pack104.Paired090.verified,`Filter106.PiecePaired10.verified,`Filter106.BookPaired.verified,`Proposals.Eight15159.checked,`Proposals.Eight15195.checked,`Proposals.Eight15165.checked,`Proposals.Eight10115.checked,`Proposals.Eight11051.checked,`Proposals.Eight10118.checked,`Proposals.Eight15568.checked,`Proposals.Eight11054.checked,`Proposals.Eight15540.checked,`Filter106.PieceSingle00.verified,`Proposals.Eight9933.checked,`Proposals.Eight10954.checked,`Proposals.Eight11573.checked,`Proposals.Eight9849.checked,`Proposals.Eight10915.checked,`Proposals.Eight10715.checked,`Proposals.Eight10593.checked,`Proposals.Eight10714.checked,`Proposals.Eight10592.checked,`Filter106.PieceSingle01.verified,`Proposals.Eight10760.checked,`Proposals.Eight10750.checked,`Proposals.Eight9850.checked,`Proposals.Eight10916.checked,`Proposals.Eight9921.checked,`Proposals.Eight10944.checked,`Proposals.Eight9928.checked,`Proposals.Eight10949.checked,`Proposals.Eight9890.checked,`Filter106.PieceSingle02.verified,`Proposals.Eight10713.checked,`Proposals.Eight10591.checked,`Proposals.Eight10102.checked,`Proposals.Eight11040.checked,`Proposals.Eight15277.checked,`Proposals.Eight9852.checked,`Proposals.Eight10918.checked,`Proposals.Eight9927.checked,`Proposals.Eight10948.checked,`Filter106.PieceSingle03.verified,`Proposals.Eight15155.checked,`Proposals.Eight9930.checked,`Proposals.Eight10951.checked,`Filter106.PieceSingle04.verified,`Filter106.BookSingle.verified,`Pack104.Arch000.core0,`Pack104.Arch000.verified,`Pack104.Arch001.core0,`Pack104.Arch001.verified,`Pack104.Arch002.core0,`Pack104.Arch002.verified,`Pack104.Arch003.core0,`Pack104.Arch003.verified,`Pack104.Arch004.core0,`Pack104.Arch004.verified,`Pack104.Arch005.core0,`Pack104.Arch005.verified,`Pack104.Arch006.core0,`Pack104.Arch006.verified,`Pack104.Arch007.core0,`Pack104.Arch007.verified,`Pack104.Arch008.core0,`Pack104.Arch008.verified,`Filter106.PieceArch00.verified,`Pack104.Arch009.core0,`Pack104.Arch009.verified,`Pack104.Arch010.core0,`Pack104.Arch010.verified,`Pack104.Arch011.core0,`Pack104.Arch011.verified,`Pack104.Arch012.core0,`Pack104.Arch012.verified,`Pack104.Arch013.core0,`Pack104.Arch013.verified,`Pack104.Arch014.core0,`Pack104.Arch014.verified,`Pack104.Arch015.core0,`Pack104.Arch015.verified,`Pack104.Arch016.core0,`Pack104.Arch016.verified,`Pack104.Arch017.core0,`Pack104.Arch017.verified,`Filter106.PieceArch01.verified,`Pack104.Arch018.core0,`Pack104.Arch018.verified,`Pack104.Arch019.core0,`Pack104.Arch019.verified,`Pack104.Arch020.core0,`Pack104.Arch020.verified,`Pack104.Arch021.core0,`Pack104.Arch021.verified,`Pack104.Arch022.core0,`Pack104.Arch022.verified,`Pack104.Arch023.core0,`Pack104.Arch023.verified,`Pack104.Arch024.core0,`Pack104.Arch024.verified,`Pack104.Arch025.core0,`Pack104.Arch025.verified,`Pack104.Arch026.core0,`Pack104.Arch026.verified,`Filter106.PieceArch02.verified,`Pack104.Arch027.core0,`Pack104.Arch027.verified,`Pack104.Arch028.core0,`Pack104.Arch028.verified,`Pack104.Arch029.core0,`Pack104.Arch029.verified,`Pack104.Arch030.core0,`Pack104.Arch030.verified,`Pack104.Arch031.core0,`Pack104.Arch031.verified,`Pack104.Arch032.core0,`Pack104.Arch032.verified,`Pack104.Arch033.core0,`Pack104.Arch033.verified,`Pack104.Arch034.core0,`Pack104.Arch034.verified,`Pack104.Arch035.core0,`Pack104.Arch035.verified,`Filter106.PieceArch03.verified,`Pack104.Arch036.core0,`Pack104.Arch036.verified,`Pack104.Arch037.core0,`Pack104.Arch037.verified,`Pack104.Arch038.core0,`Pack104.Arch038.verified,`Pack104.Arch039.core0,`Pack104.Arch039.verified,`Pack104.Arch040.core0,`Pack104.Arch040.verified,`Pack104.Arch041.core0,`Pack104.Arch041.verified,`Filter106.PieceArch04.verified,`Filter106.BookArch.verified,`Pack104.Lift000.core0,`Pack104.Lift000.verified,`Pack104.Lift001.core0,`Pack104.Lift001.verified,`Pack104.Lift002.core0,`Pack104.Lift002.verified,`Pack104.Lift003.core0,`Pack104.Lift003.verified,`Pack104.Lift004.core0,`Pack104.Lift004.verified,`Pack104.Lift005.core0,`Pack104.Lift005.verified,`Pack104.Lift006.core0,`Pack104.Lift006.verified,`Pack104.Lift007.core0,`Pack104.Lift007.verified,`Pack104.Lift008.core0,`Pack104.Lift008.verified,`Filter106.PieceLift00.verified,`Pack104.Lift009.core0,`Pack104.Lift009.verified,`Pack104.Lift010.core0,`Pack104.Lift010.verified,`Pack104.Lift011.core0,`Pack104.Lift011.verified,`Pack104.Lift012.core0,`Pack104.Lift012.verified,`Pack104.Lift013.core0,`Pack104.Lift013.verified,`Pack104.Lift014.core0,`Pack104.Lift014.verified,`Pack104.Lift015.core0,`Pack104.Lift015.verified,`Pack104.Lift016.core0,`Pack104.Lift016.verified,`Pack104.Lift017.core0,`Pack104.Lift017.verified,`Filter106.PieceLift01.verified,`Pack104.Lift018.core0,`Pack104.Lift018.verified,`Pack104.Lift019.core0,`Pack104.Lift019.verified,`Pack104.Lift020.core0,`Pack104.Lift020.verified,`Pack104.Lift021.core0,`Pack104.Lift021.verified,`Pack104.Lift022.core0,`Pack104.Lift022.verified,`Pack104.Lift023.core0,`Pack104.Lift023.verified,`Pack104.Lift024.core0,`Pack104.Lift024.verified,`Pack104.Lift025.core0,`Pack104.Lift025.verified,`Filter106.PieceLift02.verified,`Filter106.BookLift.verified,`Pack104.Hard000.core0,`Pack104.Hard000.verified,`Pack104.Hard001.core0,`Pack104.Hard001.verified,`Pack104.Hard002.core0,`Pack104.Hard002.verified,`Pack104.Hard003.core0,`Pack104.Hard003.verified,`Pack104.Hard004.core0,`Pack104.Hard004.verified,`Pack104.Hard005.core0,`Pack104.Hard005.verified,`Pack104.Hard006.core0,`Pack104.Hard006.verified,`Pack104.Hard007.core0,`Pack104.Hard007.verified,`Pack104.Hard008.core0,`Pack104.Hard008.verified,`Filter106.PieceHard00.verified,`Pack104.Hard009.core0,`Pack104.Hard009.verified,`Pack104.Hard010.core0,`Pack104.Hard010.verified,`Pack104.Hard011.core0,`Pack104.Hard011.verified,`Pack104.Hard012.core0,`Pack104.Hard012.verified,`Pack104.Hard013.core0,`Pack104.Hard013.verified,`Pack104.Hard014.core0,`Pack104.Hard014.verified,`Pack104.Hard015.core0,`Pack104.Hard015.verified,`Pack104.Hard016.core0,`Pack104.Hard016.verified,`Pack104.Hard017.core0,`Pack104.Hard017.verified,`Filter106.PieceHard01.verified,`Filter106.BookHard.verified,`Pack104.Extra000.core0,`Pack104.Extra000.core1,`Pack104.Extra000.core2,`Pack104.Extra000.core3,`Pack104.Extra000.verified,`Pack104.Extra001.core0,`Pack104.Extra001.core1,`Pack104.Extra001.core2,`Pack104.Extra001.core3,`Pack104.Extra001.verified,`Pack104.Extra002.core0,`Pack104.Extra002.core1,`Pack104.Extra002.core2,`Pack104.Extra002.core3,`Pack104.Extra002.verified,`Pack104.Extra003.core0,`Pack104.Extra003.core1,`Pack104.Extra003.core2,`Pack104.Extra003.core3,`Pack104.Extra003.verified,`Pack104.Extra004.core0,`Pack104.Extra004.core1,`Pack104.Extra004.core2,`Pack104.Extra004.core3,`Pack104.Extra004.verified,`Pack104.Extra005.core0,`Pack104.Extra005.core1,`Pack104.Extra005.core2,`Pack104.Extra005.core3,`Pack104.Extra005.verified,`Pack104.Extra006.core0,`Pack104.Extra006.core1,`Pack104.Extra006.core2,`Pack104.Extra006.core3,`Pack104.Extra006.verified,`Pack104.Extra007.core0,`Pack104.Extra007.core1,`Pack104.Extra007.core2,`Pack104.Extra007.verified,`Pack104.Extra008.core0,`Pack104.Extra008.core1,`Pack104.Extra008.core2,`Pack104.Extra008.verified,`Filter106.PieceExtra00.verified,`Pack104.Extra009.core0,`Pack104.Extra009.core1,`Pack104.Extra009.core2,`Pack104.Extra009.verified,`Pack104.Extra010.core0,`Pack104.Extra010.core1,`Pack104.Extra010.core2,`Pack104.Extra010.verified,`Pack104.Extra011.core0,`Pack104.Extra011.core1,`Pack104.Extra011.verified,`Pack104.Extra012.core0,`Pack104.Extra012.core1,`Pack104.Extra012.verified,`Pack104.Extra013.core0,`Pack104.Extra013.core1,`Pack104.Extra013.verified,`Pack104.Extra014.core0,`Pack104.Extra014.core1,`Pack104.Extra014.verified,`Pack104.Extra015.core0,`Pack104.Extra015.core1,`Pack104.Extra015.verified,`Pack104.Extra016.core0,`Pack104.Extra016.core1,`Pack104.Extra016.verified,`Pack104.Extra017.core0,`Pack104.Extra017.core1,`Pack104.Extra017.verified,`Filter106.PieceExtra01.verified,`Pack104.Extra018.core0,`Pack104.Extra018.core1,`Pack104.Extra018.verified,`Pack104.Extra019.core0,`Pack104.Extra019.core1,`Pack104.Extra019.verified,`Pack104.Extra020.core0,`Pack104.Extra020.core1,`Pack104.Extra020.verified,`Pack104.Extra021.core0,`Pack104.Extra021.core1,`Pack104.Extra021.verified,`Pack104.Extra022.core0,`Pack104.Extra022.core1,`Pack104.Extra022.verified,`Pack104.Extra023.core0,`Pack104.Extra023.core1,`Pack104.Extra023.verified,`Pack104.Extra024.core0,`Pack104.Extra024.core1,`Pack104.Extra024.verified,`Pack104.Extra025.core0,`Pack104.Extra025.verified,`Pack104.Extra026.core0,`Pack104.Extra026.verified,`Filter106.PieceExtra02.verified,`Pack104.Extra027.core0,`Pack104.Extra027.verified,`Pack104.Extra028.core0,`Pack104.Extra028.verified,`Pack104.Extra029.core0,`Pack104.Extra029.verified,`Pack104.Extra030.core0,`Pack104.Extra030.verified,`Pack104.Extra031.core0,`Pack104.Extra031.verified,`Pack104.Extra032.core0,`Pack104.Extra032.verified,`Pack104.Extra033.core0,`Pack104.Extra033.verified,`Pack104.Extra034.core0,`Pack104.Extra034.verified,`Pack104.Extra035.core0,`Pack104.Extra035.verified,`Filter106.PieceExtra03.verified,`Pack104.Extra036.core0,`Pack104.Extra036.verified,`Pack104.Extra037.core0,`Pack104.Extra037.verified,`Pack104.Extra038.core0,`Pack104.Extra038.verified,`Pack104.Extra039.core0,`Pack104.Extra039.verified,`Pack104.Extra040.core0,`Pack104.Extra040.verified,`Pack104.Extra041.core0,`Pack104.Extra041.verified,`Pack104.Extra042.core0,`Pack104.Extra042.verified,`Pack104.Extra043.core0,`Pack104.Extra043.verified,`Pack104.Extra044.core0,`Pack104.Extra044.verified,`Filter106.PieceExtra04.verified,`Pack104.Extra045.core0,`Pack104.Extra045.verified,`Pack104.Extra046.core0,`Pack104.Extra046.verified,`Pack104.Extra047.core0,`Pack104.Extra047.verified,`Pack104.Extra048.core0,`Pack104.Extra048.verified,`Pack104.Extra049.core0,`Pack104.Extra049.verified,`Pack104.Extra050.core0,`Pack104.Extra050.verified,`Pack104.Extra051.core0,`Pack104.Extra051.verified,`Pack104.Extra052.core0,`Pack104.Extra052.verified,`Pack104.Extra053.core0,`Pack104.Extra053.verified,`Filter106.PieceExtra05.verified,`Pack104.Extra054.core0,`Pack104.Extra054.verified,`Pack104.Extra055.core0,`Pack104.Extra055.verified,`Pack104.Extra056.core0,`Pack104.Extra056.verified,`Pack104.Extra057.core0,`Pack104.Extra057.verified,`Pack104.Extra058.core0,`Pack104.Extra058.verified,`Pack104.Extra059.core0,`Pack104.Extra059.verified,`Pack104.Extra060.core0,`Pack104.Extra060.verified,`Pack104.Extra061.core0,`Pack104.Extra061.verified,`Pack104.Extra062.core0,`Pack104.Extra062.verified,`Filter106.PieceExtra06.verified,`Pack104.Extra063.core0,`Pack104.Extra063.verified,`Pack104.Extra064.core0,`Pack104.Extra064.verified,`Pack104.Extra065.core0,`Pack104.Extra065.verified,`Pack104.Extra066.core0,`Pack104.Extra066.verified,`Pack104.Extra067.core0,`Pack104.Extra067.verified,`Filter106.PieceExtra07.verified,`Filter106.BookExtra.verified,`Pack104.Light000.core0,`Pack104.Light000.core1,`Pack104.Light000.core2,`Pack104.Light000.core3,`Pack104.Light000.verified,`Pack104.Light001.core0,`Pack104.Light001.core1,`Pack104.Light001.core2,`Pack104.Light001.core3,`Pack104.Light001.verified,`Pack104.Light002.core0,`Pack104.Light002.core1,`Pack104.Light002.core2,`Pack104.Light002.core3,`Pack104.Light002.verified,`Pack104.Light003.core0,`Pack104.Light003.core1,`Pack104.Light003.core2,`Pack104.Light003.core3,`Pack104.Light003.verified,`Pack104.Light004.core0,`Pack104.Light004.core1,`Pack104.Light004.core2,`Pack104.Light004.core3,`Pack104.Light004.verified,`Pack104.Light005.core0,`Pack104.Light005.core1,`Pack104.Light005.core2,`Pack104.Light005.core3,`Pack104.Light005.verified,`Pack104.Light006.core0,`Pack104.Light006.core1,`Pack104.Light006.core2,`Pack104.Light006.core3,`Pack104.Light006.verified,`Pack104.Light007.core0,`Pack104.Light007.core1,`Pack104.Light007.core2,`Pack104.Light007.core3,`Pack104.Light007.verified,`Pack104.Light008.core0,`Pack104.Light008.core1,`Pack104.Light008.core2,`Pack104.Light008.core3,`Pack104.Light008.verified,`Filter106.PieceLight00.verified,`Pack104.Light009.core0,`Pack104.Light009.core1,`Pack104.Light009.core2,`Pack104.Light009.core3,`Pack104.Light009.verified,`Pack104.Light010.core0,`Pack104.Light010.core1,`Pack104.Light010.core2,`Pack104.Light010.core3,`Pack104.Light010.verified,`Pack104.Light011.core0,`Pack104.Light011.core1,`Pack104.Light011.core2,`Pack104.Light011.core3,`Pack104.Light011.verified,`Pack104.Light012.core0,`Pack104.Light012.core1,`Pack104.Light012.core2,`Pack104.Light012.core3,`Pack104.Light012.verified,`Pack104.Light013.core0,`Pack104.Light013.core1,`Pack104.Light013.core2,`Pack104.Light013.core3,`Pack104.Light013.verified,`Pack104.Light014.core0,`Pack104.Light014.core1,`Pack104.Light014.core2,`Pack104.Light014.core3,`Pack104.Light014.verified,`Pack104.Light015.core0,`Pack104.Light015.core1,`Pack104.Light015.core2,`Pack104.Light015.core3,`Pack104.Light015.verified,`Pack104.Light016.core0,`Pack104.Light016.core1,`Pack104.Light016.core2,`Pack104.Light016.core3,`Pack104.Light016.verified,`Pack104.Light017.core0,`Pack104.Light017.core1,`Pack104.Light017.core2,`Pack104.Light017.core3,`Pack104.Light017.verified,`Filter106.PieceLight01.verified,`Pack104.Light018.core0,`Pack104.Light018.core1,`Pack104.Light018.core2,`Pack104.Light018.core3,`Pack104.Light018.verified,`Pack104.Light019.core0,`Pack104.Light019.core1,`Pack104.Light019.core2,`Pack104.Light019.core3,`Pack104.Light019.verified,`Pack104.Light020.core0,`Pack104.Light020.core1,`Pack104.Light020.core2,`Pack104.Light020.core3,`Pack104.Light020.verified,`Pack104.Light021.core0,`Pack104.Light021.core1,`Pack104.Light021.core2,`Pack104.Light021.core3,`Pack104.Light021.verified,`Pack104.Light022.core0,`Pack104.Light022.core1,`Pack104.Light022.core2,`Pack104.Light022.core3,`Pack104.Light022.verified,`Pack104.Light023.core0,`Pack104.Light023.core1,`Pack104.Light023.core2,`Pack104.Light023.core3,`Pack104.Light023.verified,`Pack104.Light024.core0,`Pack104.Light024.core1,`Pack104.Light024.core2,`Pack104.Light024.core3,`Pack104.Light024.verified,`Pack104.Light025.core0,`Pack104.Light025.core1,`Pack104.Light025.core2,`Pack104.Light025.core3,`Pack104.Light025.verified,`Pack104.Light026.core0,`Pack104.Light026.core1,`Pack104.Light026.core2,`Pack104.Light026.core3,`Pack104.Light026.verified,`Filter106.PieceLight02.verified,`Pack104.Light027.core0,`Pack104.Light027.core1,`Pack104.Light027.core2,`Pack104.Light027.core3,`Pack104.Light027.verified,`Pack104.Light028.core0,`Pack104.Light028.core1,`Pack104.Light028.core2,`Pack104.Light028.core3,`Pack104.Light028.verified,`Pack104.Light029.core0,`Pack104.Light029.core1,`Pack104.Light029.core2,`Pack104.Light029.core3,`Pack104.Light029.verified,`Pack104.Light030.core0,`Pack104.Light030.core1,`Pack104.Light030.core2,`Pack104.Light030.core3,`Pack104.Light030.verified,`Pack104.Light031.core0,`Pack104.Light031.core1,`Pack104.Light031.core2,`Pack104.Light031.core3,`Pack104.Light031.verified,`Pack104.Light032.core0,`Pack104.Light032.core1,`Pack104.Light032.core2,`Pack104.Light032.core3,`Pack104.Light032.verified,`Pack104.Light033.core0,`Pack104.Light033.core1,`Pack104.Light033.core2,`Pack104.Light033.core3,`Pack104.Light033.verified,`Pack104.Light034.core0,`Pack104.Light034.core1,`Pack104.Light034.core2,`Pack104.Light034.core3,`Pack104.Light034.verified,`Pack104.Light035.core0,`Pack104.Light035.core1,`Pack104.Light035.core2,`Pack104.Light035.core3,`Pack104.Light035.verified,`Filter106.PieceLight03.verified,`Pack104.Light036.core0,`Pack104.Light036.core1,`Pack104.Light036.core2,`Pack104.Light036.core3,`Pack104.Light036.verified,`Pack104.Light037.core0,`Pack104.Light037.core1,`Pack104.Light037.core2,`Pack104.Light037.core3,`Pack104.Light037.verified,`Pack104.Light038.core0,`Pack104.Light038.core1,`Pack104.Light038.core2,`Pack104.Light038.core3,`Pack104.Light038.verified,`Pack104.Light039.core0,`Pack104.Light039.core1,`Pack104.Light039.core2,`Pack104.Light039.core3,`Pack104.Light039.verified,`Pack104.Light040.core0,`Pack104.Light040.core1,`Pack104.Light040.core2,`Pack104.Light040.core3,`Pack104.Light040.verified,`Pack104.Light041.core0,`Pack104.Light041.core1,`Pack104.Light041.core2,`Pack104.Light041.core3,`Pack104.Light041.verified,`Pack104.Light042.core0,`Pack104.Light042.core1,`Pack104.Light042.core2,`Pack104.Light042.core3,`Pack104.Light042.verified,`Pack104.Light043.core0,`Pack104.Light043.core1,`Pack104.Light043.core2,`Pack104.Light043.core3,`Pack104.Light043.verified,`Pack104.Light044.core0,`Pack104.Light044.core1,`Pack104.Light044.core2,`Pack104.Light044.core3,`Pack104.Light044.verified,`Filter106.PieceLight04.verified,`Pack104.Light045.core0,`Pack104.Light045.core1,`Pack104.Light045.core2,`Pack104.Light045.core3,`Pack104.Light045.verified,`Pack104.Light046.core0,`Pack104.Light046.core1,`Pack104.Light046.core2,`Pack104.Light046.core3,`Pack104.Light046.verified,`Pack104.Light047.core0,`Pack104.Light047.core1,`Pack104.Light047.core2,`Pack104.Light047.core3,`Pack104.Light047.verified,`Pack104.Light048.core0,`Pack104.Light048.core1,`Pack104.Light048.core2,`Pack104.Light048.core3,`Pack104.Light048.verified,`Pack104.Light049.core0,`Pack104.Light049.core1,`Pack104.Light049.core2,`Pack104.Light049.core3,`Pack104.Light049.verified,`Pack104.Light050.core0,`Pack104.Light050.core1,`Pack104.Light050.core2,`Pack104.Light050.core3,`Pack104.Light050.verified,`Pack104.Light051.core0,`Pack104.Light051.core1,`Pack104.Light051.core2,`Pack104.Light051.core3,`Pack104.Light051.verified,`Pack104.Light052.core0,`Pack104.Light052.core1,`Pack104.Light052.core2,`Pack104.Light052.core3,`Pack104.Light052.verified,`Pack104.Light053.core0,`Pack104.Light053.core1,`Pack104.Light053.core2,`Pack104.Light053.core3,`Pack104.Light053.verified,`Filter106.PieceLight05.verified,`Pack104.Light054.core0,`Pack104.Light054.core1,`Pack104.Light054.core2,`Pack104.Light054.core3,`Pack104.Light054.verified,`Pack104.Light055.core0,`Pack104.Light055.core1,`Pack104.Light055.core2,`Pack104.Light055.core3,`Pack104.Light055.verified,`Pack104.Light056.core0,`Pack104.Light056.core1,`Pack104.Light056.core2,`Pack104.Light056.core3,`Pack104.Light056.verified,`Pack104.Light057.core0,`Pack104.Light057.core1,`Pack104.Light057.core2,`Pack104.Light057.core3,`Pack104.Light057.verified,`Pack104.Light058.core0,`Pack104.Light058.core1,`Pack104.Light058.core2,`Pack104.Light058.core3,`Pack104.Light058.verified,`Pack104.Light059.core0,`Pack104.Light059.core1,`Pack104.Light059.core2,`Pack104.Light059.core3,`Pack104.Light059.verified,`Pack104.Light060.core0,`Pack104.Light060.core1,`Pack104.Light060.core2,`Pack104.Light060.core3,`Pack104.Light060.verified,`Pack104.Light061.core0,`Pack104.Light061.core1,`Pack104.Light061.core2,`Pack104.Light061.core3,`Pack104.Light061.verified,`Pack104.Light062.core0,`Pack104.Light062.core1,`Pack104.Light062.core2,`Pack104.Light062.core3,`Pack104.Light062.verified,`Filter106.PieceLight06.verified,`Pack104.Light063.core0,`Pack104.Light063.core1,`Pack104.Light063.core2,`Pack104.Light063.core3,`Pack104.Light063.verified,`Pack104.Light064.core0,`Pack104.Light064.core1,`Pack104.Light064.core2,`Pack104.Light064.core3,`Pack104.Light064.verified,`Pack104.Light065.core0,`Pack104.Light065.core1,`Pack104.Light065.core2,`Pack104.Light065.core3,`Pack104.Light065.verified,`Pack104.Light066.core0,`Pack104.Light066.core1,`Pack104.Light066.core2,`Pack104.Light066.core3,`Pack104.Light066.verified,`Pack104.Light067.core0,`Pack104.Light067.core1,`Pack104.Light067.core2,`Pack104.Light067.core3,`Pack104.Light067.verified,`Pack104.Light068.core0,`Pack104.Light068.core1,`Pack104.Light068.core2,`Pack104.Light068.core3,`Pack104.Light068.verified,`Pack104.Light069.core0,`Pack104.Light069.core1,`Pack104.Light069.core2,`Pack104.Light069.core3,`Pack104.Light069.verified,`Pack104.Light070.core0,`Pack104.Light070.core1,`Pack104.Light070.core2,`Pack104.Light070.core3,`Pack104.Light070.verified,`Pack104.Light071.core0,`Pack104.Light071.core1,`Pack104.Light071.core2,`Pack104.Light071.core3,`Pack104.Light071.verified,`Filter106.PieceLight07.verified,`Pack104.Light072.core0,`Pack104.Light072.core1,`Pack104.Light072.core2,`Pack104.Light072.core3,`Pack104.Light072.verified,`Pack104.Light073.core0,`Pack104.Light073.core1,`Pack104.Light073.core2,`Pack104.Light073.core3,`Pack104.Light073.verified,`Pack104.Light074.core0,`Pack104.Light074.core1,`Pack104.Light074.core2,`Pack104.Light074.core3,`Pack104.Light074.verified,`Pack104.Light075.core0,`Pack104.Light075.core1,`Pack104.Light075.core2,`Pack104.Light075.core3,`Pack104.Light075.verified,`Pack104.Light076.core0,`Pack104.Light076.core1,`Pack104.Light076.core2,`Pack104.Light076.core3,`Pack104.Light076.verified,`Pack104.Light077.core0,`Pack104.Light077.core1,`Pack104.Light077.core2,`Pack104.Light077.core3,`Pack104.Light077.verified,`Pack104.Light078.core0,`Pack104.Light078.core1,`Pack104.Light078.core2,`Pack104.Light078.core3,`Pack104.Light078.verified,`Pack104.Light079.core0,`Pack104.Light079.core1,`Pack104.Light079.core2,`Pack104.Light079.core3,`Pack104.Light079.verified,`Filter106.PieceLight08.verified,`Filter106.BookLight.verified,`Pack104.Triple000.core0,`Pack104.Triple000.verified,`Pack104.Triple001.core0,`Pack104.Triple001.verified,`Pack104.Triple002.core0,`Pack104.Triple002.verified,`Pack104.Triple003.core0,`Pack104.Triple003.verified,`Pack104.Triple004.core0,`Pack104.Triple004.verified,`Pack104.Triple005.core0,`Pack104.Triple005.verified,`Pack104.Triple006.core0,`Pack104.Triple006.verified,`Pack104.Triple007.core0,`Pack104.Triple007.verified,`Pack104.Triple008.core0,`Pack104.Triple008.verified,`Filter106.PieceTriple00.verified,`Pack104.Triple009.core0,`Pack104.Triple009.verified,`Pack104.Triple010.core0,`Pack104.Triple010.verified,`Pack104.Triple011.core0,`Pack104.Triple011.verified,`Pack104.Triple012.core0,`Pack104.Triple012.verified,`Pack104.Triple013.core0,`Pack104.Triple013.verified,`Pack104.Triple014.core0,`Pack104.Triple014.verified,`Pack104.Triple015.core0,`Pack104.Triple015.verified,`Pack104.Triple016.core0,`Pack104.Triple016.verified,`Pack104.Triple017.core0,`Pack104.Triple017.verified,`Filter106.PieceTriple01.verified,`Pack104.Triple018.core0,`Pack104.Triple018.verified,`Pack104.Triple019.core0,`Pack104.Triple019.verified,`Pack104.Triple020.core0,`Pack104.Triple020.verified,`Pack104.Triple021.core0,`Pack104.Triple021.verified,`Pack104.Triple022.core0,`Pack104.Triple022.verified,`Pack104.Triple023.core0,`Pack104.Triple023.verified,`Pack104.Triple024.core0,`Pack104.Triple024.verified,`Pack104.Triple025.core0,`Pack104.Triple025.verified,`Pack104.Triple026.core0,`Pack104.Triple026.verified,`Filter106.PieceTriple02.verified,`Pack104.Triple027.core0,`Pack104.Triple027.verified,`Pack104.Triple028.core0,`Pack104.Triple028.verified,`Pack104.Triple029.core0,`Pack104.Triple029.verified,`Pack104.Triple030.core0,`Pack104.Triple030.verified,`Pack104.Triple031.core0,`Pack104.Triple031.verified,`Pack104.Triple032.core0,`Pack104.Triple032.verified,`Pack104.Triple033.core0,`Pack104.Triple033.verified,`Pack104.Triple034.core0,`Pack104.Triple034.verified,`Pack104.Triple035.core0,`Pack104.Triple035.verified,`Filter106.PieceTriple03.verified,`Pack104.Triple036.core0,`Pack104.Triple036.verified,`Pack104.Triple037.core0,`Pack104.Triple037.verified,`Pack104.Triple038.core0,`Pack104.Triple038.verified,`Pack104.Triple039.core0,`Pack104.Triple039.verified,`Pack104.Triple040.core0,`Pack104.Triple040.verified,`Pack104.Triple041.core0,`Pack104.Triple041.verified,`Pack104.Triple042.core0,`Pack104.Triple042.verified,`Pack104.Triple043.core0,`Pack104.Triple043.verified,`Pack104.Triple044.core0,`Pack104.Triple044.verified,`Filter106.PieceTriple04.verified,`Pack104.Triple045.core0,`Pack104.Triple045.verified,`Pack104.Triple046.core0,`Pack104.Triple046.verified,`Pack104.Triple047.core0,`Pack104.Triple047.verified,`Pack104.Triple048.core0,`Pack104.Triple048.verified,`Pack104.Triple049.core0,`Pack104.Triple049.verified,`Pack104.Triple050.core0,`Pack104.Triple050.verified,`Pack104.Triple051.core0,`Pack104.Triple051.verified,`Pack104.Triple052.core0,`Pack104.Triple052.verified,`Pack104.Triple053.core0,`Pack104.Triple053.verified,`Filter106.PieceTriple05.verified,`Pack104.Triple054.core0,`Pack104.Triple054.verified,`Pack104.Triple055.core0,`Pack104.Triple055.verified,`Pack104.Triple056.core0,`Pack104.Triple056.verified,`Pack104.Triple057.core0,`Pack104.Triple057.verified,`Pack104.Triple058.core0,`Pack104.Triple058.verified,`Pack104.Triple059.core0,`Pack104.Triple059.verified,`Pack104.Triple060.core0,`Pack104.Triple060.verified,`Pack104.Triple061.core0,`Pack104.Triple061.verified,`Pack104.Triple062.core0,`Pack104.Triple062.verified,`Filter106.PieceTriple06.verified,`Pack104.Triple063.core0,`Pack104.Triple063.verified,`Pack104.Triple064.core0,`Pack104.Triple064.verified,`Pack104.Triple065.core0,`Pack104.Triple065.verified,`Pack104.Triple066.core0,`Pack104.Triple066.verified,`Pack104.Triple067.core0,`Pack104.Triple067.verified,`Pack104.Triple068.core0,`Pack104.Triple068.verified,`Pack104.Triple069.core0,`Pack104.Triple069.verified,`Pack104.Triple070.core0,`Pack104.Triple070.verified,`Pack104.Triple071.core0,`Pack104.Triple071.verified,`Filter106.PieceTriple07.verified,`Pack104.Triple072.core0,`Pack104.Triple072.verified,`Pack104.Triple073.core0,`Pack104.Triple073.verified,`Pack104.Triple074.core0,`Pack104.Triple074.verified,`Pack104.Triple075.core0,`Pack104.Triple075.verified,`Pack104.Triple076.core0,`Pack104.Triple076.verified,`Pack104.Triple077.core0,`Pack104.Triple077.verified,`Pack104.Triple078.core0,`Pack104.Triple078.verified,`Pack104.Triple079.core0,`Pack104.Triple079.verified,`Pack104.Triple080.core0,`Pack104.Triple080.verified,`Filter106.PieceTriple08.verified,`Pack104.Triple081.core0,`Pack104.Triple081.verified,`Pack104.Triple082.core0,`Pack104.Triple082.verified,`Pack104.Triple083.core0,`Pack104.Triple083.verified,`Filter106.PieceTriple09.verified,`Filter106.BookTriple.verified,`Pack104.Surge000.core0,`Pack104.Surge000.core1,`Pack104.Surge000.core2,`Pack104.Surge000.core3,`Pack104.Surge000.verified,`Pack104.Surge001.core0,`Pack104.Surge001.core1,`Pack104.Surge001.core2,`Pack104.Surge001.core3,`Pack104.Surge001.verified,`Pack104.Surge002.core0,`Pack104.Surge002.core1,`Pack104.Surge002.core2,`Pack104.Surge002.core3,`Pack104.Surge002.verified,`Pack104.Surge003.core0,`Pack104.Surge003.core1,`Pack104.Surge003.core2,`Pack104.Surge003.core3,`Pack104.Surge003.verified,`Pack104.Surge004.core0,`Pack104.Surge004.core1,`Pack104.Surge004.core2,`Pack104.Surge004.core3,`Pack104.Surge004.verified,`Pack104.Surge005.core0,`Pack104.Surge005.core1,`Pack104.Surge005.core2,`Pack104.Surge005.core3,`Pack104.Surge005.verified,`Pack104.Surge006.core0,`Pack104.Surge006.core1,`Pack104.Surge006.core2,`Pack104.Surge006.verified,`Pack104.Surge007.core0,`Pack104.Surge007.core1,`Pack104.Surge007.core2,`Pack104.Surge007.verified,`Pack104.Surge008.core0,`Pack104.Surge008.core1,`Pack104.Surge008.core2,`Pack104.Surge008.verified,`Filter106.PieceSurge00.verified,`Pack104.Surge009.core0,`Pack104.Surge009.core1,`Pack104.Surge009.core2,`Pack104.Surge009.verified,`Pack104.Surge010.core0,`Pack104.Surge010.core1,`Pack104.Surge010.core2,`Pack104.Surge010.verified,`Pack104.Surge011.core0,`Pack104.Surge011.core1,`Pack104.Surge011.core2,`Pack104.Surge011.verified,`Pack104.Surge012.core0,`Pack104.Surge012.core1,`Pack104.Surge012.core2,`Pack104.Surge012.verified,`Pack104.Surge013.core0,`Pack104.Surge013.core1,`Pack104.Surge013.core2,`Pack104.Surge013.verified,`Pack104.Surge014.core0,`Pack104.Surge014.core1,`Pack104.Surge014.core2,`Pack104.Surge014.verified,`Pack104.Surge015.core0,`Pack104.Surge015.core1,`Pack104.Surge015.core2,`Pack104.Surge015.verified,`Pack104.Surge016.core0,`Pack104.Surge016.core1,`Pack104.Surge016.core2,`Pack104.Surge016.verified,`Pack104.Surge017.core0,`Pack104.Surge017.core1,`Pack104.Surge017.verified,`Filter106.PieceSurge01.verified,`Pack104.Surge018.core0,`Pack104.Surge018.core1,`Pack104.Surge018.verified,`Pack104.Surge019.core0,`Pack104.Surge019.core1,`Pack104.Surge019.verified,`Pack104.Surge020.core0,`Pack104.Surge020.core1,`Pack104.Surge020.verified,`Pack104.Surge021.core0,`Pack104.Surge021.verified,`Pack104.Surge022.core0,`Pack104.Surge022.core1,`Pack104.Surge022.verified,`Pack104.Surge023.core0,`Pack104.Surge023.verified,`Pack104.Surge024.core0,`Pack104.Surge024.verified,`Pack104.Surge025.core0,`Pack104.Surge025.core1,`Pack104.Surge025.verified,`Pack104.Surge026.core0,`Pack104.Surge026.verified,`Filter106.PieceSurge02.verified,`Pack104.Surge027.core0,`Pack104.Surge027.verified,`Pack104.Surge028.core0,`Pack104.Surge028.core1,`Pack104.Surge028.verified,`Pack104.Surge029.core0,`Pack104.Surge029.verified,`Pack104.Surge030.core0,`Pack104.Surge030.core1,`Pack104.Surge030.verified,`Pack104.Surge031.core0,`Pack104.Surge031.verified,`Pack104.Surge032.core0,`Pack104.Surge032.core1,`Pack104.Surge032.verified,`Pack104.Surge033.core0,`Pack104.Surge033.core1,`Pack104.Surge033.verified,`Pack104.Surge034.core0,`Pack104.Surge034.verified,`Pack104.Surge035.core0,`Pack104.Surge035.core1,`Pack104.Surge035.verified,`Filter106.PieceSurge03.verified,`Pack104.Surge036.core0,`Pack104.Surge036.verified,`Pack104.Surge037.core0,`Pack104.Surge037.verified,`Pack104.Surge038.core0,`Pack104.Surge038.core1,`Pack104.Surge038.core2,`Pack104.Surge038.core3,`Pack104.Surge038.verified,`Pack104.Surge039.core0,`Pack104.Surge039.core1,`Pack104.Surge039.core2,`Pack104.Surge039.verified,`Pack104.Surge040.core0,`Pack104.Surge040.core1,`Pack104.Surge040.core2,`Pack104.Surge040.verified,`Pack104.Surge041.core0,`Pack104.Surge041.core1,`Pack104.Surge041.core2,`Pack104.Surge041.verified,`Pack104.Surge042.core0,`Pack104.Surge042.core1,`Pack104.Surge042.core2,`Pack104.Surge042.core3,`Pack104.Surge042.verified,`Pack104.Surge043.core0,`Pack104.Surge043.core1,`Pack104.Surge043.core2,`Pack104.Surge043.verified,`Pack104.Surge044.core0,`Pack104.Surge044.verified,`Filter106.PieceSurge04.verified,`Pack104.Surge045.core0,`Pack104.Surge045.core1,`Pack104.Surge045.core2,`Pack104.Surge045.core3,`Pack104.Surge045.verified,`Pack104.Surge046.core0,`Pack104.Surge046.core1,`Pack104.Surge046.core2,`Pack104.Surge046.core3,`Pack104.Surge046.verified,`Pack104.Surge047.core0,`Pack104.Surge047.core1,`Pack104.Surge047.core2,`Pack104.Surge047.verified,`Pack104.Surge048.core0,`Pack104.Surge048.core1,`Pack104.Surge048.core2,`Pack104.Surge048.core3,`Pack104.Surge048.verified,`Pack104.Surge049.core0,`Pack104.Surge049.core1,`Pack104.Surge049.core2,`Pack104.Surge049.core3,`Pack104.Surge049.verified,`Pack104.Surge050.core0,`Pack104.Surge050.verified,`Pack104.Surge051.core0,`Pack104.Surge051.core1,`Pack104.Surge051.core2,`Pack104.Surge051.core3,`Pack104.Surge051.verified,`Pack104.Surge052.core0,`Pack104.Surge052.core1,`Pack104.Surge052.core2,`Pack104.Surge052.core3,`Pack104.Surge052.verified,`Pack104.Surge053.core0,`Pack104.Surge053.core1,`Pack104.Surge053.core2,`Pack104.Surge053.core3,`Pack104.Surge053.verified,`Filter106.PieceSurge05.verified,`Pack104.Surge054.core0,`Pack104.Surge054.core1,`Pack104.Surge054.core2,`Pack104.Surge054.verified,`Pack104.Surge055.core0,`Pack104.Surge055.core1,`Pack104.Surge055.core2,`Pack104.Surge055.verified,`Pack104.Surge056.core0,`Pack104.Surge056.core1,`Pack104.Surge056.core2,`Pack104.Surge056.verified,`Pack104.Surge057.core0,`Pack104.Surge057.verified,`Pack104.Surge058.core0,`Pack104.Surge058.verified,`Pack104.Surge059.core0,`Pack104.Surge059.core1,`Pack104.Surge059.core2,`Pack104.Surge059.verified,`Pack104.Surge060.core0,`Pack104.Surge060.core1,`Pack104.Surge060.verified,`Pack104.Surge061.core0,`Pack104.Surge061.core1,`Pack104.Surge061.core2,`Pack104.Surge061.verified,`Pack104.Surge062.core0,`Pack104.Surge062.core1,`Pack104.Surge062.core2,`Pack104.Surge062.verified,`Filter106.PieceSurge06.verified,`Pack104.Surge063.core0,`Pack104.Surge063.core1,`Pack104.Surge063.core2,`Pack104.Surge063.core3,`Pack104.Surge063.verified,`Pack104.Surge064.core0,`Pack104.Surge064.core1,`Pack104.Surge064.core2,`Pack104.Surge064.core3,`Pack104.Surge064.verified,`Pack104.Surge065.core0,`Pack104.Surge065.core1,`Pack104.Surge065.core2,`Pack104.Surge065.verified,`Pack104.Surge066.core0,`Pack104.Surge066.core1,`Pack104.Surge066.core2,`Pack104.Surge066.core3,`Pack104.Surge066.verified,`Pack104.Surge067.core0,`Pack104.Surge067.core1,`Pack104.Surge067.verified,`Pack104.Surge068.core0,`Pack104.Surge068.verified,`Pack104.Surge069.core0,`Pack104.Surge069.verified,`Pack104.Surge070.core0,`Pack104.Surge070.verified,`Pack104.Surge071.core0,`Pack104.Surge071.core1,`Pack104.Surge071.core2,`Pack104.Surge071.verified,`Filter106.PieceSurge07.verified,`Pack104.Surge072.core0,`Pack104.Surge072.core1,`Pack104.Surge072.core2,`Pack104.Surge072.verified,`Pack104.Surge073.core0,`Pack104.Surge073.core1,`Pack104.Surge073.core2,`Pack104.Surge073.verified,`Pack104.Surge074.core0,`Pack104.Surge074.core1,`Pack104.Surge074.core2,`Pack104.Surge074.verified,`Pack104.Surge075.core0,`Pack104.Surge075.core1,`Pack104.Surge075.verified,`Pack104.Surge076.core0,`Pack104.Surge076.verified,`Pack104.Surge077.core0,`Pack104.Surge077.core1,`Pack104.Surge077.core2,`Pack104.Surge077.verified,`Pack104.Surge078.core0,`Pack104.Surge078.core1,`Pack104.Surge078.core2,`Pack104.Surge078.verified,`Pack104.Surge079.core0,`Pack104.Surge079.verified,`Pack104.Surge080.core0,`Pack104.Surge080.verified,`Filter106.PieceSurge08.verified,`Pack104.Surge081.core0,`Pack104.Surge081.core1,`Pack104.Surge081.core2,`Pack104.Surge081.verified,`Pack104.Surge082.core0,`Pack104.Surge082.verified,`Pack104.Surge083.core0,`Pack104.Surge083.verified,`Pack104.Surge084.core0,`Pack104.Surge084.core1,`Pack104.Surge084.verified,`Pack104.Surge085.core0,`Pack104.Surge085.core1,`Pack104.Surge085.verified,`Pack104.Surge086.core0,`Pack104.Surge086.core1,`Pack104.Surge086.verified,`Pack104.Surge087.core0,`Pack104.Surge087.core1,`Pack104.Surge087.verified,`Pack104.Surge088.core0,`Pack104.Surge088.core1,`Pack104.Surge088.verified,`Pack104.Surge089.core0,`Pack104.Surge089.verified,`Filter106.PieceSurge09.verified,`Pack104.Surge090.core0,`Pack104.Surge090.verified,`Pack104.Surge091.core0,`Pack104.Surge091.verified,`Pack104.Surge092.core0,`Pack104.Surge092.verified,`Pack104.Surge093.core0,`Pack104.Surge093.verified,`Pack104.Surge094.core0,`Pack104.Surge094.verified,`Pack104.Surge095.core0,`Pack104.Surge095.core1,`Pack104.Surge095.verified,`Pack104.Surge096.core0,`Pack104.Surge096.core1,`Pack104.Surge096.core2,`Pack104.Surge096.verified,`Pack104.Surge097.core0,`Pack104.Surge097.core1,`Pack104.Surge097.verified,`Pack104.Surge098.core0,`Pack104.Surge098.core1,`Pack104.Surge098.verified,`Filter106.PieceSurge10.verified,`Pack104.Surge099.core0,`Pack104.Surge099.core1,`Pack104.Surge099.core2,`Pack104.Surge099.verified,`Filter106.PieceSurge11.verified,`Filter106.BookSurge.verified]
#eval followsBody `Filter106.eight [`Filter106.ready8,`Pack104.supplement,`Pack104.passOrder,`Checks96.eight]
#eval followsBody `Filter106.exactBank [`Filter106.exactRequired,`Filter106.ready8,`Close105.total7,`Pack104.demand8,`Filter106.split8]
#eval followsBody `Filter106.pointwise [`Filter106.checkRemaining,`Filter106.verified,`Filter106.proved,`Pack104.SignedTables.verified,`Pack104.linked,`Close105.safe7,`Filter106.ready8,`Filter106.Matched000.matched,`Filter106.Matched000.verified,`Filter106.Matched001.matched,`Filter106.Matched001.verified,`Filter106.Matched002.matched,`Filter106.Matched002.verified,`Filter106.Matched003.matched,`Filter106.Matched003.verified,`Filter106.Matched004.matched,`Filter106.Matched004.verified,`Filter106.Matched005.matched,`Filter106.Matched005.verified,`Filter106.Matched006.matched,`Filter106.Matched006.verified,`Filter106.Matched007.matched,`Filter106.Matched007.verified,`Filter106.Matched008.matched,`Filter106.Matched008.verified,`Filter106.Matched009.matched,`Filter106.Matched009.verified,`Filter106.Matched010.matched,`Filter106.Matched010.verified,`Filter106.Matched011.matched,`Filter106.Matched011.verified,`Filter106.Matched012.matched,`Filter106.Matched012.verified,`Filter106.Matched013.matched,`Filter106.Matched013.verified]
#eval followsBody `Filter106.original [`Filter106.minimum,`Pack104.oldRule]
#eval followsBody `Filter106.sameTable [`Pack104.ready,`Pack104.both,`Filter106.CombinedRows.verified]
#eval followsBody `Filter106.installed8 [`Filter106.accounting8,`Pack104.installKeys,`Filter106.CombinedRows.verified]
#eval followsBody `Filter106.available [`Filter106.CombinedRows.verified,`Pack104.lookupExists,`Filter106.domain]
#eval followsBody `Filter106.exactGap [`Filter106.absent,`Filter106.distinct,`Filter106.partition,`Filter106.domain,`Filter106.archive,`Filter106.accounting,`Filter106.asked,`Filter106.StillEight.verified,`Pack104.allDemand,`Pack104.demand7,`Filter106.accounting8]
#eval followsBody `Filter106.newMember [`Filter106.MostUsed.verified,`Filter106.NewEight.verified,`Filter106.progress,`Close105.Remaining8.verified]
#eval followsBody `Filter106.commonKeys [`Filter106.MostUsed.verified,`Filter106.CombinedRows.verified,`Pack104.installKeys]
#eval followsBody `Filter106.commonCase [`Filter106.ruleOne,`Filter106.localResult,`Pack104.passItem,`Filter106.surviving,`Filter106.missing,`Filter106.trimBank,`Filter106.newMember]
#eval followsBody `Filter106.matchOne [`Filter106.surviving,`Filter106.trimBank,`Filter106.singleIff,`Filter106.CombinedRows.verified]
#eval followsBody `Filter106.matchDisk [`Filter106.survivesDisk,`Filter106.trimSupply,`Filter106.diskIff,`Filter106.missing]
#eval followsBody `Filter106.pairKeys [`Filter106.Matched000.uses,`Filter106.Matched001.uses,`Filter106.Matched002.uses,`Filter106.Matched003.uses,`Filter106.Matched004.uses,`Filter106.Matched005.uses,`Filter106.Matched006.uses,`Filter106.Matched007.uses,`Filter106.Matched008.uses,`Filter106.Matched009.uses,`Filter106.Matched010.uses,`Filter106.Matched011.uses,`Filter106.Matched012.uses,`Filter106.Matched013.uses]
#eval followsBody `Filter106.byGroup [`Filter106.minimum,`Filter106.Regions.split,`Filter106.Regions.partition,`Filter106.Regions.separated,`Filter106.Regions.atMostOne,`Filter106.Regions.member,`Filter106.Regions.unionEq]
#eval followsBody `Filter106.localDisk [`Filter106.matchDisk,`Filter106.survivesDisk,`Filter106.trimSupply,`Filter106.diskIff,`Filter106.missing]
#eval followsBody `Filter106.Regions.split [`Filter106.Regions.partition,`Filter106.Regions.atMostOne,`Filter106.Regions.member,`Filter106.StillEight.verified,`Pack104.demand8]
#check Pack104.Swift000.core0
#print axioms Pack104.Swift000.core0
#check Pack104.Swift000.tested0
#print axioms Pack104.Swift000.tested0
#check Pack104.Swift000.core1
#print axioms Pack104.Swift000.core1
#check Pack104.Swift000.tested1
#print axioms Pack104.Swift000.tested1
#check Pack104.Swift000.core2
#print axioms Pack104.Swift000.core2
#check Pack104.Swift000.tested2
#print axioms Pack104.Swift000.tested2
#check Pack104.Swift000.proved
#print axioms Pack104.Swift000.proved
#check Pack104.Swift000.verified
#print axioms Pack104.Swift000.verified
#check Pack104.Swift001.core0
#print axioms Pack104.Swift001.core0
#check Pack104.Swift001.tested0
#print axioms Pack104.Swift001.tested0
#check Pack104.Swift001.core1
#print axioms Pack104.Swift001.core1
#check Pack104.Swift001.tested1
#print axioms Pack104.Swift001.tested1
#check Pack104.Swift001.core2
#print axioms Pack104.Swift001.core2
#check Pack104.Swift001.tested2
#print axioms Pack104.Swift001.tested2
#check Pack104.Swift001.proved
#print axioms Pack104.Swift001.proved
#check Pack104.Swift001.verified
#print axioms Pack104.Swift001.verified
#check Pack104.Swift002.core0
#print axioms Pack104.Swift002.core0
#check Pack104.Swift002.tested0
#print axioms Pack104.Swift002.tested0
#check Pack104.Swift002.core1
#print axioms Pack104.Swift002.core1
#check Pack104.Swift002.tested1
#print axioms Pack104.Swift002.tested1
#check Pack104.Swift002.core2
#print axioms Pack104.Swift002.core2
#check Pack104.Swift002.tested2
#print axioms Pack104.Swift002.tested2
#check Pack104.Swift002.proved
#print axioms Pack104.Swift002.proved
#check Pack104.Swift002.verified
#print axioms Pack104.Swift002.verified
#check Pack104.Swift003.core0
#print axioms Pack104.Swift003.core0
#check Pack104.Swift003.tested0
#print axioms Pack104.Swift003.tested0
#check Pack104.Swift003.core1
#print axioms Pack104.Swift003.core1
#check Pack104.Swift003.tested1
#print axioms Pack104.Swift003.tested1
#check Pack104.Swift003.proved
#print axioms Pack104.Swift003.proved
#check Pack104.Swift003.verified
#print axioms Pack104.Swift003.verified
#check Pack104.Swift004.core0
#print axioms Pack104.Swift004.core0
#check Pack104.Swift004.tested0
#print axioms Pack104.Swift004.tested0
#check Pack104.Swift004.core1
#print axioms Pack104.Swift004.core1
#check Pack104.Swift004.tested1
#print axioms Pack104.Swift004.tested1
#check Pack104.Swift004.proved
#print axioms Pack104.Swift004.proved
#check Pack104.Swift004.verified
#print axioms Pack104.Swift004.verified
#check Pack104.Swift005.core0
#print axioms Pack104.Swift005.core0
#check Pack104.Swift005.tested0
#print axioms Pack104.Swift005.tested0
#check Pack104.Swift005.core1
#print axioms Pack104.Swift005.core1
#check Pack104.Swift005.tested1
#print axioms Pack104.Swift005.tested1
#check Pack104.Swift005.proved
#print axioms Pack104.Swift005.proved
#check Pack104.Swift005.verified
#print axioms Pack104.Swift005.verified
#check Pack104.Swift006.core0
#print axioms Pack104.Swift006.core0
#check Pack104.Swift006.tested0
#print axioms Pack104.Swift006.tested0
#check Pack104.Swift006.core1
#print axioms Pack104.Swift006.core1
#check Pack104.Swift006.tested1
#print axioms Pack104.Swift006.tested1
#check Pack104.Swift006.proved
#print axioms Pack104.Swift006.proved
#check Pack104.Swift006.verified
#print axioms Pack104.Swift006.verified
#check Pack104.Swift007.core0
#print axioms Pack104.Swift007.core0
#check Pack104.Swift007.tested0
#print axioms Pack104.Swift007.tested0
#check Pack104.Swift007.proved
#print axioms Pack104.Swift007.proved
#check Pack104.Swift007.verified
#print axioms Pack104.Swift007.verified
#check Pack104.Swift008.core0
#print axioms Pack104.Swift008.core0
#check Pack104.Swift008.tested0
#print axioms Pack104.Swift008.tested0
#check Pack104.Swift008.proved
#print axioms Pack104.Swift008.proved
#check Pack104.Swift008.verified
#print axioms Pack104.Swift008.verified
#check Filter106.PieceSwift00.verified
#print axioms Filter106.PieceSwift00.verified
#check Pack104.Swift009.core0
#print axioms Pack104.Swift009.core0
#check Pack104.Swift009.tested0
#print axioms Pack104.Swift009.tested0
#check Pack104.Swift009.proved
#print axioms Pack104.Swift009.proved
#check Pack104.Swift009.verified
#print axioms Pack104.Swift009.verified
#check Pack104.Swift010.core0
#print axioms Pack104.Swift010.core0
#check Pack104.Swift010.tested0
#print axioms Pack104.Swift010.tested0
#check Pack104.Swift010.proved
#print axioms Pack104.Swift010.proved
#check Pack104.Swift010.verified
#print axioms Pack104.Swift010.verified
#check Pack104.Swift011.core0
#print axioms Pack104.Swift011.core0
#check Pack104.Swift011.tested0
#print axioms Pack104.Swift011.tested0
#check Pack104.Swift011.proved
#print axioms Pack104.Swift011.proved
#check Pack104.Swift011.verified
#print axioms Pack104.Swift011.verified
#check Pack104.Swift012.core0
#print axioms Pack104.Swift012.core0
#check Pack104.Swift012.tested0
#print axioms Pack104.Swift012.tested0
#check Pack104.Swift012.proved
#print axioms Pack104.Swift012.proved
#check Pack104.Swift012.verified
#print axioms Pack104.Swift012.verified
#check Pack104.Swift013.core0
#print axioms Pack104.Swift013.core0
#check Pack104.Swift013.tested0
#print axioms Pack104.Swift013.tested0
#check Pack104.Swift013.proved
#print axioms Pack104.Swift013.proved
#check Pack104.Swift013.verified
#print axioms Pack104.Swift013.verified
#check Pack104.Swift014.core0
#print axioms Pack104.Swift014.core0
#check Pack104.Swift014.tested0
#print axioms Pack104.Swift014.tested0
#check Pack104.Swift014.proved
#print axioms Pack104.Swift014.proved
#check Pack104.Swift014.verified
#print axioms Pack104.Swift014.verified
#check Pack104.Swift015.core0
#print axioms Pack104.Swift015.core0
#check Pack104.Swift015.tested0
#print axioms Pack104.Swift015.tested0
#check Pack104.Swift015.proved
#print axioms Pack104.Swift015.proved
#check Pack104.Swift015.verified
#print axioms Pack104.Swift015.verified
#check Pack104.Swift016.core0
#print axioms Pack104.Swift016.core0
#check Pack104.Swift016.tested0
#print axioms Pack104.Swift016.tested0
#check Pack104.Swift016.proved
#print axioms Pack104.Swift016.proved
#check Pack104.Swift016.verified
#print axioms Pack104.Swift016.verified
#check Pack104.Swift017.core0
#print axioms Pack104.Swift017.core0
#check Pack104.Swift017.tested0
#print axioms Pack104.Swift017.tested0
#check Pack104.Swift017.proved
#print axioms Pack104.Swift017.proved
#check Pack104.Swift017.verified
#print axioms Pack104.Swift017.verified
#check Filter106.PieceSwift01.verified
#print axioms Filter106.PieceSwift01.verified
#check Pack104.Swift018.core0
#print axioms Pack104.Swift018.core0
#check Pack104.Swift018.tested0
#print axioms Pack104.Swift018.tested0
#check Pack104.Swift018.proved
#print axioms Pack104.Swift018.proved
#check Pack104.Swift018.verified
#print axioms Pack104.Swift018.verified
#check Filter106.PieceSwift02.verified
#print axioms Filter106.PieceSwift02.verified
#check Filter106.BookSwift.verified
#print axioms Filter106.BookSwift.verified
#check Pack104.Clear000.core0
#print axioms Pack104.Clear000.core0
#check Pack104.Clear000.tested0
#print axioms Pack104.Clear000.tested0
#check Pack104.Clear000.core1
#print axioms Pack104.Clear000.core1
#check Pack104.Clear000.tested1
#print axioms Pack104.Clear000.tested1
#check Pack104.Clear000.core2
#print axioms Pack104.Clear000.core2
#check Pack104.Clear000.tested2
#print axioms Pack104.Clear000.tested2
#check Pack104.Clear000.core3
#print axioms Pack104.Clear000.core3
#check Pack104.Clear000.tested3
#print axioms Pack104.Clear000.tested3
#check Pack104.Clear000.proved
#print axioms Pack104.Clear000.proved
#check Pack104.Clear000.verified
#print axioms Pack104.Clear000.verified
#check Pack104.Clear001.core0
#print axioms Pack104.Clear001.core0
#check Pack104.Clear001.tested0
#print axioms Pack104.Clear001.tested0
#check Pack104.Clear001.core1
#print axioms Pack104.Clear001.core1
#check Pack104.Clear001.tested1
#print axioms Pack104.Clear001.tested1
#check Pack104.Clear001.core2
#print axioms Pack104.Clear001.core2
#check Pack104.Clear001.tested2
#print axioms Pack104.Clear001.tested2
#check Pack104.Clear001.core3
#print axioms Pack104.Clear001.core3
#check Pack104.Clear001.tested3
#print axioms Pack104.Clear001.tested3
#check Pack104.Clear001.proved
#print axioms Pack104.Clear001.proved
#check Pack104.Clear001.verified
#print axioms Pack104.Clear001.verified
#check Pack104.Clear002.core0
#print axioms Pack104.Clear002.core0
#check Pack104.Clear002.tested0
#print axioms Pack104.Clear002.tested0
#check Pack104.Clear002.core1
#print axioms Pack104.Clear002.core1
#check Pack104.Clear002.tested1
#print axioms Pack104.Clear002.tested1
#check Pack104.Clear002.core2
#print axioms Pack104.Clear002.core2
#check Pack104.Clear002.tested2
#print axioms Pack104.Clear002.tested2
#check Pack104.Clear002.proved
#print axioms Pack104.Clear002.proved
#check Pack104.Clear002.verified
#print axioms Pack104.Clear002.verified
#check Pack104.Clear003.core0
#print axioms Pack104.Clear003.core0
#check Pack104.Clear003.tested0
#print axioms Pack104.Clear003.tested0
#check Pack104.Clear003.core1
#print axioms Pack104.Clear003.core1
#check Pack104.Clear003.tested1
#print axioms Pack104.Clear003.tested1
#check Pack104.Clear003.proved
#print axioms Pack104.Clear003.proved
#check Pack104.Clear003.verified
#print axioms Pack104.Clear003.verified
#check Pack104.Clear004.core0
#print axioms Pack104.Clear004.core0
#check Pack104.Clear004.tested0
#print axioms Pack104.Clear004.tested0
#check Pack104.Clear004.core1
#print axioms Pack104.Clear004.core1
#check Pack104.Clear004.tested1
#print axioms Pack104.Clear004.tested1
#check Pack104.Clear004.proved
#print axioms Pack104.Clear004.proved
#check Pack104.Clear004.verified
#print axioms Pack104.Clear004.verified
#check Pack104.Clear005.core0
#print axioms Pack104.Clear005.core0
#check Pack104.Clear005.tested0
#print axioms Pack104.Clear005.tested0
#check Pack104.Clear005.core1
#print axioms Pack104.Clear005.core1
#check Pack104.Clear005.tested1
#print axioms Pack104.Clear005.tested1
#check Pack104.Clear005.proved
#print axioms Pack104.Clear005.proved
#check Pack104.Clear005.verified
#print axioms Pack104.Clear005.verified
#check Pack104.Clear006.core0
#print axioms Pack104.Clear006.core0
#check Pack104.Clear006.tested0
#print axioms Pack104.Clear006.tested0
#check Pack104.Clear006.core1
#print axioms Pack104.Clear006.core1
#check Pack104.Clear006.tested1
#print axioms Pack104.Clear006.tested1
#check Pack104.Clear006.proved
#print axioms Pack104.Clear006.proved
#check Pack104.Clear006.verified
#print axioms Pack104.Clear006.verified
#check Pack104.Clear007.core0
#print axioms Pack104.Clear007.core0
#check Pack104.Clear007.tested0
#print axioms Pack104.Clear007.tested0
#check Pack104.Clear007.core1
#print axioms Pack104.Clear007.core1
#check Pack104.Clear007.tested1
#print axioms Pack104.Clear007.tested1
#check Pack104.Clear007.proved
#print axioms Pack104.Clear007.proved
#check Pack104.Clear007.verified
#print axioms Pack104.Clear007.verified
#check Pack104.Clear008.core0
#print axioms Pack104.Clear008.core0
#check Pack104.Clear008.tested0
#print axioms Pack104.Clear008.tested0
#check Pack104.Clear008.core1
#print axioms Pack104.Clear008.core1
#check Pack104.Clear008.tested1
#print axioms Pack104.Clear008.tested1
#check Pack104.Clear008.proved
#print axioms Pack104.Clear008.proved
#check Pack104.Clear008.verified
#print axioms Pack104.Clear008.verified
#check Filter106.PieceClear00.verified
#print axioms Filter106.PieceClear00.verified
#check Pack104.Clear009.core0
#print axioms Pack104.Clear009.core0
#check Pack104.Clear009.tested0
#print axioms Pack104.Clear009.tested0
#check Pack104.Clear009.proved
#print axioms Pack104.Clear009.proved
#check Pack104.Clear009.verified
#print axioms Pack104.Clear009.verified
#check Pack104.Clear010.core0
#print axioms Pack104.Clear010.core0
#check Pack104.Clear010.tested0
#print axioms Pack104.Clear010.tested0
#check Pack104.Clear010.proved
#print axioms Pack104.Clear010.proved
#check Pack104.Clear010.verified
#print axioms Pack104.Clear010.verified
#check Pack104.Clear011.core0
#print axioms Pack104.Clear011.core0
#check Pack104.Clear011.tested0
#print axioms Pack104.Clear011.tested0
#check Pack104.Clear011.proved
#print axioms Pack104.Clear011.proved
#check Pack104.Clear011.verified
#print axioms Pack104.Clear011.verified
#check Pack104.Clear012.core0
#print axioms Pack104.Clear012.core0
#check Pack104.Clear012.tested0
#print axioms Pack104.Clear012.tested0
#check Pack104.Clear012.proved
#print axioms Pack104.Clear012.proved
#check Pack104.Clear012.verified
#print axioms Pack104.Clear012.verified
#check Pack104.Clear013.core0
#print axioms Pack104.Clear013.core0
#check Pack104.Clear013.tested0
#print axioms Pack104.Clear013.tested0
#check Pack104.Clear013.proved
#print axioms Pack104.Clear013.proved
#check Pack104.Clear013.verified
#print axioms Pack104.Clear013.verified
#check Pack104.Clear014.core0
#print axioms Pack104.Clear014.core0
#check Pack104.Clear014.tested0
#print axioms Pack104.Clear014.tested0
#check Pack104.Clear014.proved
#print axioms Pack104.Clear014.proved
#check Pack104.Clear014.verified
#print axioms Pack104.Clear014.verified
#check Pack104.Clear015.core0
#print axioms Pack104.Clear015.core0
#check Pack104.Clear015.tested0
#print axioms Pack104.Clear015.tested0
#check Pack104.Clear015.proved
#print axioms Pack104.Clear015.proved
#check Pack104.Clear015.verified
#print axioms Pack104.Clear015.verified
#check Filter106.PieceClear01.verified
#print axioms Filter106.PieceClear01.verified
#check Filter106.BookClear.verified
#print axioms Filter106.BookClear.verified
#check Pack104.Paired000.core0
#print axioms Pack104.Paired000.core0
#check Pack104.Paired000.tested0
#print axioms Pack104.Paired000.tested0
#check Pack104.Paired000.core1
#print axioms Pack104.Paired000.core1
#check Pack104.Paired000.tested1
#print axioms Pack104.Paired000.tested1
#check Pack104.Paired000.core2
#print axioms Pack104.Paired000.core2
#check Pack104.Paired000.tested2
#print axioms Pack104.Paired000.tested2
#check Pack104.Paired000.core3
#print axioms Pack104.Paired000.core3
#check Pack104.Paired000.tested3
#print axioms Pack104.Paired000.tested3
#check Pack104.Paired000.proved
#print axioms Pack104.Paired000.proved
#check Pack104.Paired000.verified
#print axioms Pack104.Paired000.verified
#check Pack104.Paired001.core0
#print axioms Pack104.Paired001.core0
#check Pack104.Paired001.tested0
#print axioms Pack104.Paired001.tested0
#check Pack104.Paired001.core1
#print axioms Pack104.Paired001.core1
#check Pack104.Paired001.tested1
#print axioms Pack104.Paired001.tested1
#check Pack104.Paired001.core2
#print axioms Pack104.Paired001.core2
#check Pack104.Paired001.tested2
#print axioms Pack104.Paired001.tested2
#check Pack104.Paired001.core3
#print axioms Pack104.Paired001.core3
#check Pack104.Paired001.tested3
#print axioms Pack104.Paired001.tested3
#check Pack104.Paired001.proved
#print axioms Pack104.Paired001.proved
#check Pack104.Paired001.verified
#print axioms Pack104.Paired001.verified
#check Pack104.Paired002.core0
#print axioms Pack104.Paired002.core0
#check Pack104.Paired002.tested0
#print axioms Pack104.Paired002.tested0
#check Pack104.Paired002.core1
#print axioms Pack104.Paired002.core1
#check Pack104.Paired002.tested1
#print axioms Pack104.Paired002.tested1
#check Pack104.Paired002.core2
#print axioms Pack104.Paired002.core2
#check Pack104.Paired002.tested2
#print axioms Pack104.Paired002.tested2
#check Pack104.Paired002.core3
#print axioms Pack104.Paired002.core3
#check Pack104.Paired002.tested3
#print axioms Pack104.Paired002.tested3
#check Pack104.Paired002.proved
#print axioms Pack104.Paired002.proved
#check Pack104.Paired002.verified
#print axioms Pack104.Paired002.verified
#check Pack104.Paired003.core0
#print axioms Pack104.Paired003.core0
#check Pack104.Paired003.tested0
#print axioms Pack104.Paired003.tested0
#check Pack104.Paired003.core1
#print axioms Pack104.Paired003.core1
#check Pack104.Paired003.tested1
#print axioms Pack104.Paired003.tested1
#check Pack104.Paired003.core2
#print axioms Pack104.Paired003.core2
#check Pack104.Paired003.tested2
#print axioms Pack104.Paired003.tested2
#check Pack104.Paired003.core3
#print axioms Pack104.Paired003.core3
#check Pack104.Paired003.tested3
#print axioms Pack104.Paired003.tested3
#check Pack104.Paired003.proved
#print axioms Pack104.Paired003.proved
#check Pack104.Paired003.verified
#print axioms Pack104.Paired003.verified
#check Pack104.Paired004.core0
#print axioms Pack104.Paired004.core0
#check Pack104.Paired004.tested0
#print axioms Pack104.Paired004.tested0
#check Pack104.Paired004.core1
#print axioms Pack104.Paired004.core1
#check Pack104.Paired004.tested1
#print axioms Pack104.Paired004.tested1
#check Pack104.Paired004.core2
#print axioms Pack104.Paired004.core2
#check Pack104.Paired004.tested2
#print axioms Pack104.Paired004.tested2
#check Pack104.Paired004.core3
#print axioms Pack104.Paired004.core3
#check Pack104.Paired004.tested3
#print axioms Pack104.Paired004.tested3
#check Pack104.Paired004.proved
#print axioms Pack104.Paired004.proved
#check Pack104.Paired004.verified
#print axioms Pack104.Paired004.verified
#check Pack104.Paired005.core0
#print axioms Pack104.Paired005.core0
#check Pack104.Paired005.tested0
#print axioms Pack104.Paired005.tested0
#check Pack104.Paired005.core1
#print axioms Pack104.Paired005.core1
#check Pack104.Paired005.tested1
#print axioms Pack104.Paired005.tested1
#check Pack104.Paired005.core2
#print axioms Pack104.Paired005.core2
#check Pack104.Paired005.tested2
#print axioms Pack104.Paired005.tested2
#check Pack104.Paired005.core3
#print axioms Pack104.Paired005.core3
#check Pack104.Paired005.tested3
#print axioms Pack104.Paired005.tested3
#check Pack104.Paired005.proved
#print axioms Pack104.Paired005.proved
#check Pack104.Paired005.verified
#print axioms Pack104.Paired005.verified
#check Pack104.Paired006.core0
#print axioms Pack104.Paired006.core0
#check Pack104.Paired006.tested0
#print axioms Pack104.Paired006.tested0
#check Pack104.Paired006.core1
#print axioms Pack104.Paired006.core1
#check Pack104.Paired006.tested1
#print axioms Pack104.Paired006.tested1
#check Pack104.Paired006.core2
#print axioms Pack104.Paired006.core2
#check Pack104.Paired006.tested2
#print axioms Pack104.Paired006.tested2
#check Pack104.Paired006.core3
#print axioms Pack104.Paired006.core3
#check Pack104.Paired006.tested3
#print axioms Pack104.Paired006.tested3
#check Pack104.Paired006.proved
#print axioms Pack104.Paired006.proved
#check Pack104.Paired006.verified
#print axioms Pack104.Paired006.verified
#check Pack104.Paired007.core0
#print axioms Pack104.Paired007.core0
#check Pack104.Paired007.tested0
#print axioms Pack104.Paired007.tested0
#check Pack104.Paired007.core1
#print axioms Pack104.Paired007.core1
#check Pack104.Paired007.tested1
#print axioms Pack104.Paired007.tested1
#check Pack104.Paired007.core2
#print axioms Pack104.Paired007.core2
#check Pack104.Paired007.tested2
#print axioms Pack104.Paired007.tested2
#check Pack104.Paired007.core3
#print axioms Pack104.Paired007.core3
#check Pack104.Paired007.tested3
#print axioms Pack104.Paired007.tested3
#check Pack104.Paired007.proved
#print axioms Pack104.Paired007.proved
#check Pack104.Paired007.verified
#print axioms Pack104.Paired007.verified
#check Pack104.Paired008.core0
#print axioms Pack104.Paired008.core0
#check Pack104.Paired008.tested0
#print axioms Pack104.Paired008.tested0
#check Pack104.Paired008.core1
#print axioms Pack104.Paired008.core1
#check Pack104.Paired008.tested1
#print axioms Pack104.Paired008.tested1
#check Pack104.Paired008.core2
#print axioms Pack104.Paired008.core2
#check Pack104.Paired008.tested2
#print axioms Pack104.Paired008.tested2
#check Pack104.Paired008.core3
#print axioms Pack104.Paired008.core3
#check Pack104.Paired008.tested3
#print axioms Pack104.Paired008.tested3
#check Pack104.Paired008.proved
#print axioms Pack104.Paired008.proved
#check Pack104.Paired008.verified
#print axioms Pack104.Paired008.verified
#check Filter106.PiecePaired00.verified
#print axioms Filter106.PiecePaired00.verified
#check Pack104.Paired009.core0
#print axioms Pack104.Paired009.core0
#check Pack104.Paired009.tested0
#print axioms Pack104.Paired009.tested0
#check Pack104.Paired009.core1
#print axioms Pack104.Paired009.core1
#check Pack104.Paired009.tested1
#print axioms Pack104.Paired009.tested1
#check Pack104.Paired009.core2
#print axioms Pack104.Paired009.core2
#check Pack104.Paired009.tested2
#print axioms Pack104.Paired009.tested2
#check Pack104.Paired009.core3
#print axioms Pack104.Paired009.core3
#check Pack104.Paired009.tested3
#print axioms Pack104.Paired009.tested3
#check Pack104.Paired009.proved
#print axioms Pack104.Paired009.proved
#check Pack104.Paired009.verified
#print axioms Pack104.Paired009.verified
#check Pack104.Paired010.core0
#print axioms Pack104.Paired010.core0
#check Pack104.Paired010.tested0
#print axioms Pack104.Paired010.tested0
#check Pack104.Paired010.core1
#print axioms Pack104.Paired010.core1
#check Pack104.Paired010.tested1
#print axioms Pack104.Paired010.tested1
#check Pack104.Paired010.core2
#print axioms Pack104.Paired010.core2
#check Pack104.Paired010.tested2
#print axioms Pack104.Paired010.tested2
#check Pack104.Paired010.proved
#print axioms Pack104.Paired010.proved
#check Pack104.Paired010.verified
#print axioms Pack104.Paired010.verified
#check Pack104.Paired011.core0
#print axioms Pack104.Paired011.core0
#check Pack104.Paired011.tested0
#print axioms Pack104.Paired011.tested0
#check Pack104.Paired011.core1
#print axioms Pack104.Paired011.core1
#check Pack104.Paired011.tested1
#print axioms Pack104.Paired011.tested1
#check Pack104.Paired011.core2
#print axioms Pack104.Paired011.core2
#check Pack104.Paired011.tested2
#print axioms Pack104.Paired011.tested2
#check Pack104.Paired011.proved
#print axioms Pack104.Paired011.proved
#check Pack104.Paired011.verified
#print axioms Pack104.Paired011.verified
#check Pack104.Paired012.core0
#print axioms Pack104.Paired012.core0
#check Pack104.Paired012.tested0
#print axioms Pack104.Paired012.tested0
#check Pack104.Paired012.core1
#print axioms Pack104.Paired012.core1
#check Pack104.Paired012.tested1
#print axioms Pack104.Paired012.tested1
#check Pack104.Paired012.core2
#print axioms Pack104.Paired012.core2
#check Pack104.Paired012.tested2
#print axioms Pack104.Paired012.tested2
#check Pack104.Paired012.proved
#print axioms Pack104.Paired012.proved
#check Pack104.Paired012.verified
#print axioms Pack104.Paired012.verified
#check Pack104.Paired013.core0
#print axioms Pack104.Paired013.core0
#check Pack104.Paired013.tested0
#print axioms Pack104.Paired013.tested0
#check Pack104.Paired013.core1
#print axioms Pack104.Paired013.core1
#check Pack104.Paired013.tested1
#print axioms Pack104.Paired013.tested1
#check Pack104.Paired013.core2
#print axioms Pack104.Paired013.core2
#check Pack104.Paired013.tested2
#print axioms Pack104.Paired013.tested2
#check Pack104.Paired013.proved
#print axioms Pack104.Paired013.proved
#check Pack104.Paired013.verified
#print axioms Pack104.Paired013.verified
#check Pack104.Paired014.core0
#print axioms Pack104.Paired014.core0
#check Pack104.Paired014.tested0
#print axioms Pack104.Paired014.tested0
#check Pack104.Paired014.core1
#print axioms Pack104.Paired014.core1
#check Pack104.Paired014.tested1
#print axioms Pack104.Paired014.tested1
#check Pack104.Paired014.core2
#print axioms Pack104.Paired014.core2
#check Pack104.Paired014.tested2
#print axioms Pack104.Paired014.tested2
#check Pack104.Paired014.proved
#print axioms Pack104.Paired014.proved
#check Pack104.Paired014.verified
#print axioms Pack104.Paired014.verified
#check Pack104.Paired015.core0
#print axioms Pack104.Paired015.core0
#check Pack104.Paired015.tested0
#print axioms Pack104.Paired015.tested0
#check Pack104.Paired015.core1
#print axioms Pack104.Paired015.core1
#check Pack104.Paired015.tested1
#print axioms Pack104.Paired015.tested1
#check Pack104.Paired015.core2
#print axioms Pack104.Paired015.core2
#check Pack104.Paired015.tested2
#print axioms Pack104.Paired015.tested2
#check Pack104.Paired015.proved
#print axioms Pack104.Paired015.proved
#check Pack104.Paired015.verified
#print axioms Pack104.Paired015.verified
#check Pack104.Paired016.core0
#print axioms Pack104.Paired016.core0
#check Pack104.Paired016.tested0
#print axioms Pack104.Paired016.tested0
#check Pack104.Paired016.core1
#print axioms Pack104.Paired016.core1
#check Pack104.Paired016.tested1
#print axioms Pack104.Paired016.tested1
#check Pack104.Paired016.core2
#print axioms Pack104.Paired016.core2
#check Pack104.Paired016.tested2
#print axioms Pack104.Paired016.tested2
#check Pack104.Paired016.proved
#print axioms Pack104.Paired016.proved
#check Pack104.Paired016.verified
#print axioms Pack104.Paired016.verified
#check Pack104.Paired017.core0
#print axioms Pack104.Paired017.core0
#check Pack104.Paired017.tested0
#print axioms Pack104.Paired017.tested0
#check Pack104.Paired017.core1
#print axioms Pack104.Paired017.core1
#check Pack104.Paired017.tested1
#print axioms Pack104.Paired017.tested1
#check Pack104.Paired017.core2
#print axioms Pack104.Paired017.core2
#check Pack104.Paired017.tested2
#print axioms Pack104.Paired017.tested2
#check Pack104.Paired017.proved
#print axioms Pack104.Paired017.proved
#check Pack104.Paired017.verified
#print axioms Pack104.Paired017.verified
#check Filter106.PiecePaired01.verified
#print axioms Filter106.PiecePaired01.verified
#check Pack104.Paired018.core0
#print axioms Pack104.Paired018.core0
#check Pack104.Paired018.tested0
#print axioms Pack104.Paired018.tested0
#check Pack104.Paired018.core1
#print axioms Pack104.Paired018.core1
#check Pack104.Paired018.tested1
#print axioms Pack104.Paired018.tested1
#check Pack104.Paired018.core2
#print axioms Pack104.Paired018.core2
#check Pack104.Paired018.tested2
#print axioms Pack104.Paired018.tested2
#check Pack104.Paired018.proved
#print axioms Pack104.Paired018.proved
#check Pack104.Paired018.verified
#print axioms Pack104.Paired018.verified
#check Pack104.Paired019.core0
#print axioms Pack104.Paired019.core0
#check Pack104.Paired019.tested0
#print axioms Pack104.Paired019.tested0
#check Pack104.Paired019.core1
#print axioms Pack104.Paired019.core1
#check Pack104.Paired019.tested1
#print axioms Pack104.Paired019.tested1
#check Pack104.Paired019.proved
#print axioms Pack104.Paired019.proved
#check Pack104.Paired019.verified
#print axioms Pack104.Paired019.verified
#check Pack104.Paired020.core0
#print axioms Pack104.Paired020.core0
#check Pack104.Paired020.tested0
#print axioms Pack104.Paired020.tested0
#check Pack104.Paired020.core1
#print axioms Pack104.Paired020.core1
#check Pack104.Paired020.tested1
#print axioms Pack104.Paired020.tested1
#check Pack104.Paired020.proved
#print axioms Pack104.Paired020.proved
#check Pack104.Paired020.verified
#print axioms Pack104.Paired020.verified
#check Pack104.Paired021.core0
#print axioms Pack104.Paired021.core0
#check Pack104.Paired021.tested0
#print axioms Pack104.Paired021.tested0
#check Pack104.Paired021.core1
#print axioms Pack104.Paired021.core1
#check Pack104.Paired021.tested1
#print axioms Pack104.Paired021.tested1
#check Pack104.Paired021.proved
#print axioms Pack104.Paired021.proved
#check Pack104.Paired021.verified
#print axioms Pack104.Paired021.verified
#check Pack104.Paired022.core0
#print axioms Pack104.Paired022.core0
#check Pack104.Paired022.tested0
#print axioms Pack104.Paired022.tested0
#check Pack104.Paired022.core1
#print axioms Pack104.Paired022.core1
#check Pack104.Paired022.tested1
#print axioms Pack104.Paired022.tested1
#check Pack104.Paired022.proved
#print axioms Pack104.Paired022.proved
#check Pack104.Paired022.verified
#print axioms Pack104.Paired022.verified
#check Pack104.Paired023.core0
#print axioms Pack104.Paired023.core0
#check Pack104.Paired023.tested0
#print axioms Pack104.Paired023.tested0
#check Pack104.Paired023.core1
#print axioms Pack104.Paired023.core1
#check Pack104.Paired023.tested1
#print axioms Pack104.Paired023.tested1
#check Pack104.Paired023.proved
#print axioms Pack104.Paired023.proved
#check Pack104.Paired023.verified
#print axioms Pack104.Paired023.verified
#check Pack104.Paired024.core0
#print axioms Pack104.Paired024.core0
#check Pack104.Paired024.tested0
#print axioms Pack104.Paired024.tested0
#check Pack104.Paired024.core1
#print axioms Pack104.Paired024.core1
#check Pack104.Paired024.tested1
#print axioms Pack104.Paired024.tested1
#check Pack104.Paired024.proved
#print axioms Pack104.Paired024.proved
#check Pack104.Paired024.verified
#print axioms Pack104.Paired024.verified
#check Pack104.Paired025.core0
#print axioms Pack104.Paired025.core0
#check Pack104.Paired025.tested0
#print axioms Pack104.Paired025.tested0
#check Pack104.Paired025.core1
#print axioms Pack104.Paired025.core1
#check Pack104.Paired025.tested1
#print axioms Pack104.Paired025.tested1
#check Pack104.Paired025.proved
#print axioms Pack104.Paired025.proved
#check Pack104.Paired025.verified
#print axioms Pack104.Paired025.verified
#check Pack104.Paired026.core0
#print axioms Pack104.Paired026.core0
#check Pack104.Paired026.tested0
#print axioms Pack104.Paired026.tested0
#check Pack104.Paired026.core1
#print axioms Pack104.Paired026.core1
#check Pack104.Paired026.tested1
#print axioms Pack104.Paired026.tested1
#check Pack104.Paired026.proved
#print axioms Pack104.Paired026.proved
#check Pack104.Paired026.verified
#print axioms Pack104.Paired026.verified
#check Filter106.PiecePaired02.verified
#print axioms Filter106.PiecePaired02.verified
#check Pack104.Paired027.core0
#print axioms Pack104.Paired027.core0
#check Pack104.Paired027.tested0
#print axioms Pack104.Paired027.tested0
#check Pack104.Paired027.core1
#print axioms Pack104.Paired027.core1
#check Pack104.Paired027.tested1
#print axioms Pack104.Paired027.tested1
#check Pack104.Paired027.proved
#print axioms Pack104.Paired027.proved
#check Pack104.Paired027.verified
#print axioms Pack104.Paired027.verified
#check Pack104.Paired028.core0
#print axioms Pack104.Paired028.core0
#check Pack104.Paired028.tested0
#print axioms Pack104.Paired028.tested0
#check Pack104.Paired028.core1
#print axioms Pack104.Paired028.core1
#check Pack104.Paired028.tested1
#print axioms Pack104.Paired028.tested1
#check Pack104.Paired028.proved
#print axioms Pack104.Paired028.proved
#check Pack104.Paired028.verified
#print axioms Pack104.Paired028.verified
#check Pack104.Paired029.core0
#print axioms Pack104.Paired029.core0
#check Pack104.Paired029.tested0
#print axioms Pack104.Paired029.tested0
#check Pack104.Paired029.core1
#print axioms Pack104.Paired029.core1
#check Pack104.Paired029.tested1
#print axioms Pack104.Paired029.tested1
#check Pack104.Paired029.proved
#print axioms Pack104.Paired029.proved
#check Pack104.Paired029.verified
#print axioms Pack104.Paired029.verified
#check Pack104.Paired030.core0
#print axioms Pack104.Paired030.core0
#check Pack104.Paired030.tested0
#print axioms Pack104.Paired030.tested0
#check Pack104.Paired030.core1
#print axioms Pack104.Paired030.core1
#check Pack104.Paired030.tested1
#print axioms Pack104.Paired030.tested1
#check Pack104.Paired030.proved
#print axioms Pack104.Paired030.proved
#check Pack104.Paired030.verified
#print axioms Pack104.Paired030.verified
#check Pack104.Paired031.core0
#print axioms Pack104.Paired031.core0
#check Pack104.Paired031.tested0
#print axioms Pack104.Paired031.tested0
#check Pack104.Paired031.core1
#print axioms Pack104.Paired031.core1
#check Pack104.Paired031.tested1
#print axioms Pack104.Paired031.tested1
#check Pack104.Paired031.proved
#print axioms Pack104.Paired031.proved
#check Pack104.Paired031.verified
#print axioms Pack104.Paired031.verified
#check Pack104.Paired032.core0
#print axioms Pack104.Paired032.core0
#check Pack104.Paired032.tested0
#print axioms Pack104.Paired032.tested0
#check Pack104.Paired032.core1
#print axioms Pack104.Paired032.core1
#check Pack104.Paired032.tested1
#print axioms Pack104.Paired032.tested1
#check Pack104.Paired032.proved
#print axioms Pack104.Paired032.proved
#check Pack104.Paired032.verified
#print axioms Pack104.Paired032.verified
#check Pack104.Paired033.core0
#print axioms Pack104.Paired033.core0
#check Pack104.Paired033.tested0
#print axioms Pack104.Paired033.tested0
#check Pack104.Paired033.core1
#print axioms Pack104.Paired033.core1
#check Pack104.Paired033.tested1
#print axioms Pack104.Paired033.tested1
#check Pack104.Paired033.proved
#print axioms Pack104.Paired033.proved
#check Pack104.Paired033.verified
#print axioms Pack104.Paired033.verified
#check Pack104.Paired034.core0
#print axioms Pack104.Paired034.core0
#check Pack104.Paired034.tested0
#print axioms Pack104.Paired034.tested0
#check Pack104.Paired034.core1
#print axioms Pack104.Paired034.core1
#check Pack104.Paired034.tested1
#print axioms Pack104.Paired034.tested1
#check Pack104.Paired034.proved
#print axioms Pack104.Paired034.proved
#check Pack104.Paired034.verified
#print axioms Pack104.Paired034.verified
#check Pack104.Paired035.core0
#print axioms Pack104.Paired035.core0
#check Pack104.Paired035.tested0
#print axioms Pack104.Paired035.tested0
#check Pack104.Paired035.core1
#print axioms Pack104.Paired035.core1
#check Pack104.Paired035.tested1
#print axioms Pack104.Paired035.tested1
#check Pack104.Paired035.proved
#print axioms Pack104.Paired035.proved
#check Pack104.Paired035.verified
#print axioms Pack104.Paired035.verified
#check Filter106.PiecePaired03.verified
#print axioms Filter106.PiecePaired03.verified
#check Pack104.Paired036.core0
#print axioms Pack104.Paired036.core0
#check Pack104.Paired036.tested0
#print axioms Pack104.Paired036.tested0
#check Pack104.Paired036.core1
#print axioms Pack104.Paired036.core1
#check Pack104.Paired036.tested1
#print axioms Pack104.Paired036.tested1
#check Pack104.Paired036.proved
#print axioms Pack104.Paired036.proved
#check Pack104.Paired036.verified
#print axioms Pack104.Paired036.verified
#check Pack104.Paired037.core0
#print axioms Pack104.Paired037.core0
#check Pack104.Paired037.tested0
#print axioms Pack104.Paired037.tested0
#check Pack104.Paired037.core1
#print axioms Pack104.Paired037.core1
#check Pack104.Paired037.tested1
#print axioms Pack104.Paired037.tested1
#check Pack104.Paired037.proved
#print axioms Pack104.Paired037.proved
#check Pack104.Paired037.verified
#print axioms Pack104.Paired037.verified
#check Pack104.Paired038.core0
#print axioms Pack104.Paired038.core0
#check Pack104.Paired038.tested0
#print axioms Pack104.Paired038.tested0
#check Pack104.Paired038.core1
#print axioms Pack104.Paired038.core1
#check Pack104.Paired038.tested1
#print axioms Pack104.Paired038.tested1
#check Pack104.Paired038.proved
#print axioms Pack104.Paired038.proved
#check Pack104.Paired038.verified
#print axioms Pack104.Paired038.verified
#check Pack104.Paired039.core0
#print axioms Pack104.Paired039.core0
#check Pack104.Paired039.tested0
#print axioms Pack104.Paired039.tested0
#check Pack104.Paired039.core1
#print axioms Pack104.Paired039.core1
#check Pack104.Paired039.tested1
#print axioms Pack104.Paired039.tested1
#check Pack104.Paired039.proved
#print axioms Pack104.Paired039.proved
#check Pack104.Paired039.verified
#print axioms Pack104.Paired039.verified
#check Pack104.Paired040.core0
#print axioms Pack104.Paired040.core0
#check Pack104.Paired040.tested0
#print axioms Pack104.Paired040.tested0
#check Pack104.Paired040.core1
#print axioms Pack104.Paired040.core1
#check Pack104.Paired040.tested1
#print axioms Pack104.Paired040.tested1
#check Pack104.Paired040.proved
#print axioms Pack104.Paired040.proved
#check Pack104.Paired040.verified
#print axioms Pack104.Paired040.verified
#check Pack104.Paired041.core0
#print axioms Pack104.Paired041.core0
#check Pack104.Paired041.tested0
#print axioms Pack104.Paired041.tested0
#check Pack104.Paired041.core1
#print axioms Pack104.Paired041.core1
#check Pack104.Paired041.tested1
#print axioms Pack104.Paired041.tested1
#check Pack104.Paired041.proved
#print axioms Pack104.Paired041.proved
#check Pack104.Paired041.verified
#print axioms Pack104.Paired041.verified
#check Pack104.Paired042.core0
#print axioms Pack104.Paired042.core0
#check Pack104.Paired042.tested0
#print axioms Pack104.Paired042.tested0
#check Pack104.Paired042.core1
#print axioms Pack104.Paired042.core1
#check Pack104.Paired042.tested1
#print axioms Pack104.Paired042.tested1
#check Pack104.Paired042.proved
#print axioms Pack104.Paired042.proved
#check Pack104.Paired042.verified
#print axioms Pack104.Paired042.verified
#check Pack104.Paired043.core0
#print axioms Pack104.Paired043.core0
#check Pack104.Paired043.tested0
#print axioms Pack104.Paired043.tested0
#check Pack104.Paired043.core1
#print axioms Pack104.Paired043.core1
#check Pack104.Paired043.tested1
#print axioms Pack104.Paired043.tested1
#check Pack104.Paired043.proved
#print axioms Pack104.Paired043.proved
#check Pack104.Paired043.verified
#print axioms Pack104.Paired043.verified
#check Pack104.Paired044.core0
#print axioms Pack104.Paired044.core0
#check Pack104.Paired044.tested0
#print axioms Pack104.Paired044.tested0
#check Pack104.Paired044.proved
#print axioms Pack104.Paired044.proved
#check Pack104.Paired044.verified
#print axioms Pack104.Paired044.verified
#check Filter106.PiecePaired04.verified
#print axioms Filter106.PiecePaired04.verified
#check Pack104.Paired045.core0
#print axioms Pack104.Paired045.core0
#check Pack104.Paired045.tested0
#print axioms Pack104.Paired045.tested0
#check Pack104.Paired045.proved
#print axioms Pack104.Paired045.proved
#check Pack104.Paired045.verified
#print axioms Pack104.Paired045.verified
#check Pack104.Paired046.core0
#print axioms Pack104.Paired046.core0
#check Pack104.Paired046.tested0
#print axioms Pack104.Paired046.tested0
#check Pack104.Paired046.proved
#print axioms Pack104.Paired046.proved
#check Pack104.Paired046.verified
#print axioms Pack104.Paired046.verified
#check Pack104.Paired047.core0
#print axioms Pack104.Paired047.core0
#check Pack104.Paired047.tested0
#print axioms Pack104.Paired047.tested0
#check Pack104.Paired047.proved
#print axioms Pack104.Paired047.proved
#check Pack104.Paired047.verified
#print axioms Pack104.Paired047.verified
#check Pack104.Paired048.core0
#print axioms Pack104.Paired048.core0
#check Pack104.Paired048.tested0
#print axioms Pack104.Paired048.tested0
#check Pack104.Paired048.proved
#print axioms Pack104.Paired048.proved
#check Pack104.Paired048.verified
#print axioms Pack104.Paired048.verified
#check Pack104.Paired049.core0
#print axioms Pack104.Paired049.core0
#check Pack104.Paired049.tested0
#print axioms Pack104.Paired049.tested0
#check Pack104.Paired049.proved
#print axioms Pack104.Paired049.proved
#check Pack104.Paired049.verified
#print axioms Pack104.Paired049.verified
#check Pack104.Paired050.core0
#print axioms Pack104.Paired050.core0
#check Pack104.Paired050.tested0
#print axioms Pack104.Paired050.tested0
#check Pack104.Paired050.proved
#print axioms Pack104.Paired050.proved
#check Pack104.Paired050.verified
#print axioms Pack104.Paired050.verified
#check Pack104.Paired051.core0
#print axioms Pack104.Paired051.core0
#check Pack104.Paired051.tested0
#print axioms Pack104.Paired051.tested0
#check Pack104.Paired051.proved
#print axioms Pack104.Paired051.proved
#check Pack104.Paired051.verified
#print axioms Pack104.Paired051.verified
#check Pack104.Paired052.core0
#print axioms Pack104.Paired052.core0
#check Pack104.Paired052.tested0
#print axioms Pack104.Paired052.tested0
#check Pack104.Paired052.proved
#print axioms Pack104.Paired052.proved
#check Pack104.Paired052.verified
#print axioms Pack104.Paired052.verified
#check Pack104.Paired053.core0
#print axioms Pack104.Paired053.core0
#check Pack104.Paired053.tested0
#print axioms Pack104.Paired053.tested0
#check Pack104.Paired053.proved
#print axioms Pack104.Paired053.proved
#check Pack104.Paired053.verified
#print axioms Pack104.Paired053.verified
#check Filter106.PiecePaired05.verified
#print axioms Filter106.PiecePaired05.verified
#check Pack104.Paired054.core0
#print axioms Pack104.Paired054.core0
#check Pack104.Paired054.tested0
#print axioms Pack104.Paired054.tested0
#check Pack104.Paired054.proved
#print axioms Pack104.Paired054.proved
#check Pack104.Paired054.verified
#print axioms Pack104.Paired054.verified
#check Pack104.Paired055.core0
#print axioms Pack104.Paired055.core0
#check Pack104.Paired055.tested0
#print axioms Pack104.Paired055.tested0
#check Pack104.Paired055.proved
#print axioms Pack104.Paired055.proved
#check Pack104.Paired055.verified
#print axioms Pack104.Paired055.verified
#check Pack104.Paired056.core0
#print axioms Pack104.Paired056.core0
#check Pack104.Paired056.tested0
#print axioms Pack104.Paired056.tested0
#check Pack104.Paired056.proved
#print axioms Pack104.Paired056.proved
#check Pack104.Paired056.verified
#print axioms Pack104.Paired056.verified
#check Pack104.Paired057.core0
#print axioms Pack104.Paired057.core0
#check Pack104.Paired057.tested0
#print axioms Pack104.Paired057.tested0
#check Pack104.Paired057.proved
#print axioms Pack104.Paired057.proved
#check Pack104.Paired057.verified
#print axioms Pack104.Paired057.verified
#check Pack104.Paired058.core0
#print axioms Pack104.Paired058.core0
#check Pack104.Paired058.tested0
#print axioms Pack104.Paired058.tested0
#check Pack104.Paired058.proved
#print axioms Pack104.Paired058.proved
#check Pack104.Paired058.verified
#print axioms Pack104.Paired058.verified
#check Pack104.Paired059.core0
#print axioms Pack104.Paired059.core0
#check Pack104.Paired059.tested0
#print axioms Pack104.Paired059.tested0
#check Pack104.Paired059.proved
#print axioms Pack104.Paired059.proved
#check Pack104.Paired059.verified
#print axioms Pack104.Paired059.verified
#check Pack104.Paired060.core0
#print axioms Pack104.Paired060.core0
#check Pack104.Paired060.tested0
#print axioms Pack104.Paired060.tested0
#check Pack104.Paired060.proved
#print axioms Pack104.Paired060.proved
#check Pack104.Paired060.verified
#print axioms Pack104.Paired060.verified
#check Pack104.Paired061.core0
#print axioms Pack104.Paired061.core0
#check Pack104.Paired061.tested0
#print axioms Pack104.Paired061.tested0
#check Pack104.Paired061.proved
#print axioms Pack104.Paired061.proved
#check Pack104.Paired061.verified
#print axioms Pack104.Paired061.verified
#check Pack104.Paired062.core0
#print axioms Pack104.Paired062.core0
#check Pack104.Paired062.tested0
#print axioms Pack104.Paired062.tested0
#check Pack104.Paired062.proved
#print axioms Pack104.Paired062.proved
#check Pack104.Paired062.verified
#print axioms Pack104.Paired062.verified
#check Filter106.PiecePaired06.verified
#print axioms Filter106.PiecePaired06.verified
#check Pack104.Paired063.core0
#print axioms Pack104.Paired063.core0
#check Pack104.Paired063.tested0
#print axioms Pack104.Paired063.tested0
#check Pack104.Paired063.proved
#print axioms Pack104.Paired063.proved
#check Pack104.Paired063.verified
#print axioms Pack104.Paired063.verified
#check Pack104.Paired064.core0
#print axioms Pack104.Paired064.core0
#check Pack104.Paired064.tested0
#print axioms Pack104.Paired064.tested0
#check Pack104.Paired064.proved
#print axioms Pack104.Paired064.proved
#check Pack104.Paired064.verified
#print axioms Pack104.Paired064.verified
#check Pack104.Paired065.core0
#print axioms Pack104.Paired065.core0
#check Pack104.Paired065.tested0
#print axioms Pack104.Paired065.tested0
#check Pack104.Paired065.proved
#print axioms Pack104.Paired065.proved
#check Pack104.Paired065.verified
#print axioms Pack104.Paired065.verified
#check Pack104.Paired066.core0
#print axioms Pack104.Paired066.core0
#check Pack104.Paired066.tested0
#print axioms Pack104.Paired066.tested0
#check Pack104.Paired066.proved
#print axioms Pack104.Paired066.proved
#check Pack104.Paired066.verified
#print axioms Pack104.Paired066.verified
#check Pack104.Paired067.core0
#print axioms Pack104.Paired067.core0
#check Pack104.Paired067.tested0
#print axioms Pack104.Paired067.tested0
#check Pack104.Paired067.proved
#print axioms Pack104.Paired067.proved
#check Pack104.Paired067.verified
#print axioms Pack104.Paired067.verified
#check Pack104.Paired068.core0
#print axioms Pack104.Paired068.core0
#check Pack104.Paired068.tested0
#print axioms Pack104.Paired068.tested0
#check Pack104.Paired068.proved
#print axioms Pack104.Paired068.proved
#check Pack104.Paired068.verified
#print axioms Pack104.Paired068.verified
#check Pack104.Paired069.core0
#print axioms Pack104.Paired069.core0
#check Pack104.Paired069.tested0
#print axioms Pack104.Paired069.tested0
#check Pack104.Paired069.proved
#print axioms Pack104.Paired069.proved
#check Pack104.Paired069.verified
#print axioms Pack104.Paired069.verified
#check Pack104.Paired070.core0
#print axioms Pack104.Paired070.core0
#check Pack104.Paired070.tested0
#print axioms Pack104.Paired070.tested0
#check Pack104.Paired070.proved
#print axioms Pack104.Paired070.proved
#check Pack104.Paired070.verified
#print axioms Pack104.Paired070.verified
#check Pack104.Paired071.core0
#print axioms Pack104.Paired071.core0
#check Pack104.Paired071.tested0
#print axioms Pack104.Paired071.tested0
#check Pack104.Paired071.proved
#print axioms Pack104.Paired071.proved
#check Pack104.Paired071.verified
#print axioms Pack104.Paired071.verified
#check Filter106.PiecePaired07.verified
#print axioms Filter106.PiecePaired07.verified
#check Pack104.Paired072.core0
#print axioms Pack104.Paired072.core0
#check Pack104.Paired072.tested0
#print axioms Pack104.Paired072.tested0
#check Pack104.Paired072.proved
#print axioms Pack104.Paired072.proved
#check Pack104.Paired072.verified
#print axioms Pack104.Paired072.verified
#check Pack104.Paired073.core0
#print axioms Pack104.Paired073.core0
#check Pack104.Paired073.tested0
#print axioms Pack104.Paired073.tested0
#check Pack104.Paired073.proved
#print axioms Pack104.Paired073.proved
#check Pack104.Paired073.verified
#print axioms Pack104.Paired073.verified
#check Pack104.Paired074.core0
#print axioms Pack104.Paired074.core0
#check Pack104.Paired074.tested0
#print axioms Pack104.Paired074.tested0
#check Pack104.Paired074.proved
#print axioms Pack104.Paired074.proved
#check Pack104.Paired074.verified
#print axioms Pack104.Paired074.verified
#check Pack104.Paired075.core0
#print axioms Pack104.Paired075.core0
#check Pack104.Paired075.tested0
#print axioms Pack104.Paired075.tested0
#check Pack104.Paired075.proved
#print axioms Pack104.Paired075.proved
#check Pack104.Paired075.verified
#print axioms Pack104.Paired075.verified
#check Pack104.Paired076.core0
#print axioms Pack104.Paired076.core0
#check Pack104.Paired076.tested0
#print axioms Pack104.Paired076.tested0
#check Pack104.Paired076.proved
#print axioms Pack104.Paired076.proved
#check Pack104.Paired076.verified
#print axioms Pack104.Paired076.verified
#check Pack104.Paired077.core0
#print axioms Pack104.Paired077.core0
#check Pack104.Paired077.tested0
#print axioms Pack104.Paired077.tested0
#check Pack104.Paired077.proved
#print axioms Pack104.Paired077.proved
#check Pack104.Paired077.verified
#print axioms Pack104.Paired077.verified
#check Pack104.Paired078.core0
#print axioms Pack104.Paired078.core0
#check Pack104.Paired078.tested0
#print axioms Pack104.Paired078.tested0
#check Pack104.Paired078.proved
#print axioms Pack104.Paired078.proved
#check Pack104.Paired078.verified
#print axioms Pack104.Paired078.verified
#check Pack104.Paired079.core0
#print axioms Pack104.Paired079.core0
#check Pack104.Paired079.tested0
#print axioms Pack104.Paired079.tested0
#check Pack104.Paired079.proved
#print axioms Pack104.Paired079.proved
#check Pack104.Paired079.verified
#print axioms Pack104.Paired079.verified
#check Pack104.Paired080.core0
#print axioms Pack104.Paired080.core0
#check Pack104.Paired080.tested0
#print axioms Pack104.Paired080.tested0
#check Pack104.Paired080.proved
#print axioms Pack104.Paired080.proved
#check Pack104.Paired080.verified
#print axioms Pack104.Paired080.verified
#check Filter106.PiecePaired08.verified
#print axioms Filter106.PiecePaired08.verified
#check Pack104.Paired081.core0
#print axioms Pack104.Paired081.core0
#check Pack104.Paired081.tested0
#print axioms Pack104.Paired081.tested0
#check Pack104.Paired081.proved
#print axioms Pack104.Paired081.proved
#check Pack104.Paired081.verified
#print axioms Pack104.Paired081.verified
#check Pack104.Paired082.core0
#print axioms Pack104.Paired082.core0
#check Pack104.Paired082.tested0
#print axioms Pack104.Paired082.tested0
#check Pack104.Paired082.proved
#print axioms Pack104.Paired082.proved
#check Pack104.Paired082.verified
#print axioms Pack104.Paired082.verified
#check Pack104.Paired083.core0
#print axioms Pack104.Paired083.core0
#check Pack104.Paired083.tested0
#print axioms Pack104.Paired083.tested0
#check Pack104.Paired083.proved
#print axioms Pack104.Paired083.proved
#check Pack104.Paired083.verified
#print axioms Pack104.Paired083.verified
#check Pack104.Paired084.core0
#print axioms Pack104.Paired084.core0
#check Pack104.Paired084.tested0
#print axioms Pack104.Paired084.tested0
#check Pack104.Paired084.proved
#print axioms Pack104.Paired084.proved
#check Pack104.Paired084.verified
#print axioms Pack104.Paired084.verified
#check Pack104.Paired085.core0
#print axioms Pack104.Paired085.core0
#check Pack104.Paired085.tested0
#print axioms Pack104.Paired085.tested0
#check Pack104.Paired085.proved
#print axioms Pack104.Paired085.proved
#check Pack104.Paired085.verified
#print axioms Pack104.Paired085.verified
#check Pack104.Paired086.core0
#print axioms Pack104.Paired086.core0
#check Pack104.Paired086.tested0
#print axioms Pack104.Paired086.tested0
#check Pack104.Paired086.proved
#print axioms Pack104.Paired086.proved
#check Pack104.Paired086.verified
#print axioms Pack104.Paired086.verified
#check Pack104.Paired087.core0
#print axioms Pack104.Paired087.core0
#check Pack104.Paired087.tested0
#print axioms Pack104.Paired087.tested0
#check Pack104.Paired087.proved
#print axioms Pack104.Paired087.proved
#check Pack104.Paired087.verified
#print axioms Pack104.Paired087.verified
#check Pack104.Paired088.core0
#print axioms Pack104.Paired088.core0
#check Pack104.Paired088.tested0
#print axioms Pack104.Paired088.tested0
#check Pack104.Paired088.proved
#print axioms Pack104.Paired088.proved
#check Pack104.Paired088.verified
#print axioms Pack104.Paired088.verified
#check Pack104.Paired089.core0
#print axioms Pack104.Paired089.core0
#check Pack104.Paired089.tested0
#print axioms Pack104.Paired089.tested0
#check Pack104.Paired089.proved
#print axioms Pack104.Paired089.proved
#check Pack104.Paired089.verified
#print axioms Pack104.Paired089.verified
#check Filter106.PiecePaired09.verified
#print axioms Filter106.PiecePaired09.verified
#check Pack104.Paired090.core0
#print axioms Pack104.Paired090.core0
#check Pack104.Paired090.tested0
#print axioms Pack104.Paired090.tested0
#check Pack104.Paired090.proved
#print axioms Pack104.Paired090.proved
#check Pack104.Paired090.verified
#print axioms Pack104.Paired090.verified
#check Filter106.PiecePaired10.verified
#print axioms Filter106.PiecePaired10.verified
#check Filter106.BookPaired.verified
#print axioms Filter106.BookPaired.verified
#check Proposals.Eight15159.checked
#print axioms Proposals.Eight15159.checked
#check Proposals.Eight15195.checked
#print axioms Proposals.Eight15195.checked
#check Proposals.Eight15165.checked
#print axioms Proposals.Eight15165.checked
#check Proposals.Eight10115.checked
#print axioms Proposals.Eight10115.checked
#check Proposals.Eight11051.checked
#print axioms Proposals.Eight11051.checked
#check Proposals.Eight10118.checked
#print axioms Proposals.Eight10118.checked
#check Proposals.Eight15568.checked
#print axioms Proposals.Eight15568.checked
#check Proposals.Eight11054.checked
#print axioms Proposals.Eight11054.checked
#check Proposals.Eight15540.checked
#print axioms Proposals.Eight15540.checked
#check Filter106.PieceSingle00.verified
#print axioms Filter106.PieceSingle00.verified
#check Proposals.Eight9933.checked
#print axioms Proposals.Eight9933.checked
#check Proposals.Eight10954.checked
#print axioms Proposals.Eight10954.checked
#check Proposals.Eight11573.checked
#print axioms Proposals.Eight11573.checked
#check Proposals.Eight9849.checked
#print axioms Proposals.Eight9849.checked
#check Proposals.Eight10915.checked
#print axioms Proposals.Eight10915.checked
#check Proposals.Eight10715.checked
#print axioms Proposals.Eight10715.checked
#check Proposals.Eight10593.checked
#print axioms Proposals.Eight10593.checked
#check Proposals.Eight10714.checked
#print axioms Proposals.Eight10714.checked
#check Proposals.Eight10592.checked
#print axioms Proposals.Eight10592.checked
#check Filter106.PieceSingle01.verified
#print axioms Filter106.PieceSingle01.verified
#check Proposals.Eight10760.checked
#print axioms Proposals.Eight10760.checked
#check Proposals.Eight10750.checked
#print axioms Proposals.Eight10750.checked
#check Proposals.Eight9850.checked
#print axioms Proposals.Eight9850.checked
#check Proposals.Eight10916.checked
#print axioms Proposals.Eight10916.checked
#check Proposals.Eight9921.checked
#print axioms Proposals.Eight9921.checked
#check Proposals.Eight10944.checked
#print axioms Proposals.Eight10944.checked
#check Proposals.Eight9928.checked
#print axioms Proposals.Eight9928.checked
#check Proposals.Eight10949.checked
#print axioms Proposals.Eight10949.checked
#check Proposals.Eight9890.checked
#print axioms Proposals.Eight9890.checked
#check Filter106.PieceSingle02.verified
#print axioms Filter106.PieceSingle02.verified
#check Proposals.Eight10713.checked
#print axioms Proposals.Eight10713.checked
#check Proposals.Eight10591.checked
#print axioms Proposals.Eight10591.checked
#check Proposals.Eight10102.checked
#print axioms Proposals.Eight10102.checked
#check Proposals.Eight11040.checked
#print axioms Proposals.Eight11040.checked
#check Proposals.Eight15277.checked
#print axioms Proposals.Eight15277.checked
#check Proposals.Eight9852.checked
#print axioms Proposals.Eight9852.checked
#check Proposals.Eight10918.checked
#print axioms Proposals.Eight10918.checked
#check Proposals.Eight9927.checked
#print axioms Proposals.Eight9927.checked
#check Proposals.Eight10948.checked
#print axioms Proposals.Eight10948.checked
#check Filter106.PieceSingle03.verified
#print axioms Filter106.PieceSingle03.verified
#check Proposals.Eight15155.checked
#print axioms Proposals.Eight15155.checked
#check Proposals.Eight9930.checked
#print axioms Proposals.Eight9930.checked
#check Proposals.Eight10951.checked
#print axioms Proposals.Eight10951.checked
#check Filter106.PieceSingle04.verified
#print axioms Filter106.PieceSingle04.verified
#check Filter106.BookSingle.verified
#print axioms Filter106.BookSingle.verified
#check Pack104.Arch000.core0
#print axioms Pack104.Arch000.core0
#check Pack104.Arch000.tested0
#print axioms Pack104.Arch000.tested0
#check Pack104.Arch000.proved
#print axioms Pack104.Arch000.proved
#check Pack104.Arch000.verified
#print axioms Pack104.Arch000.verified
#check Pack104.Arch001.core0
#print axioms Pack104.Arch001.core0
#check Pack104.Arch001.tested0
#print axioms Pack104.Arch001.tested0
#check Pack104.Arch001.proved
#print axioms Pack104.Arch001.proved
#check Pack104.Arch001.verified
#print axioms Pack104.Arch001.verified
#check Pack104.Arch002.core0
#print axioms Pack104.Arch002.core0
#check Pack104.Arch002.tested0
#print axioms Pack104.Arch002.tested0
#check Pack104.Arch002.proved
#print axioms Pack104.Arch002.proved
#check Pack104.Arch002.verified
#print axioms Pack104.Arch002.verified
#check Pack104.Arch003.core0
#print axioms Pack104.Arch003.core0
#check Pack104.Arch003.tested0
#print axioms Pack104.Arch003.tested0
#check Pack104.Arch003.proved
#print axioms Pack104.Arch003.proved
#check Pack104.Arch003.verified
#print axioms Pack104.Arch003.verified
#check Pack104.Arch004.core0
#print axioms Pack104.Arch004.core0
#check Pack104.Arch004.tested0
#print axioms Pack104.Arch004.tested0
#check Pack104.Arch004.proved
#print axioms Pack104.Arch004.proved
#check Pack104.Arch004.verified
#print axioms Pack104.Arch004.verified
#check Pack104.Arch005.core0
#print axioms Pack104.Arch005.core0
#check Pack104.Arch005.tested0
#print axioms Pack104.Arch005.tested0
#check Pack104.Arch005.proved
#print axioms Pack104.Arch005.proved
#check Pack104.Arch005.verified
#print axioms Pack104.Arch005.verified
#check Pack104.Arch006.core0
#print axioms Pack104.Arch006.core0
#check Pack104.Arch006.tested0
#print axioms Pack104.Arch006.tested0
#check Pack104.Arch006.proved
#print axioms Pack104.Arch006.proved
#check Pack104.Arch006.verified
#print axioms Pack104.Arch006.verified
#check Pack104.Arch007.core0
#print axioms Pack104.Arch007.core0
#check Pack104.Arch007.tested0
#print axioms Pack104.Arch007.tested0
#check Pack104.Arch007.proved
#print axioms Pack104.Arch007.proved
#check Pack104.Arch007.verified
#print axioms Pack104.Arch007.verified
#check Pack104.Arch008.core0
#print axioms Pack104.Arch008.core0
#check Pack104.Arch008.tested0
#print axioms Pack104.Arch008.tested0
#check Pack104.Arch008.proved
#print axioms Pack104.Arch008.proved
#check Pack104.Arch008.verified
#print axioms Pack104.Arch008.verified
#check Filter106.PieceArch00.verified
#print axioms Filter106.PieceArch00.verified
#check Pack104.Arch009.core0
#print axioms Pack104.Arch009.core0
#check Pack104.Arch009.tested0
#print axioms Pack104.Arch009.tested0
#check Pack104.Arch009.proved
#print axioms Pack104.Arch009.proved
#check Pack104.Arch009.verified
#print axioms Pack104.Arch009.verified
#check Pack104.Arch010.core0
#print axioms Pack104.Arch010.core0
#check Pack104.Arch010.tested0
#print axioms Pack104.Arch010.tested0
#check Pack104.Arch010.proved
#print axioms Pack104.Arch010.proved
#check Pack104.Arch010.verified
#print axioms Pack104.Arch010.verified
#check Pack104.Arch011.core0
#print axioms Pack104.Arch011.core0
#check Pack104.Arch011.tested0
#print axioms Pack104.Arch011.tested0
#check Pack104.Arch011.proved
#print axioms Pack104.Arch011.proved
#check Pack104.Arch011.verified
#print axioms Pack104.Arch011.verified
#check Pack104.Arch012.core0
#print axioms Pack104.Arch012.core0
#check Pack104.Arch012.tested0
#print axioms Pack104.Arch012.tested0
#check Pack104.Arch012.proved
#print axioms Pack104.Arch012.proved
#check Pack104.Arch012.verified
#print axioms Pack104.Arch012.verified
#check Pack104.Arch013.core0
#print axioms Pack104.Arch013.core0
#check Pack104.Arch013.tested0
#print axioms Pack104.Arch013.tested0
#check Pack104.Arch013.proved
#print axioms Pack104.Arch013.proved
#check Pack104.Arch013.verified
#print axioms Pack104.Arch013.verified
#check Pack104.Arch014.core0
#print axioms Pack104.Arch014.core0
#check Pack104.Arch014.tested0
#print axioms Pack104.Arch014.tested0
#check Pack104.Arch014.proved
#print axioms Pack104.Arch014.proved
#check Pack104.Arch014.verified
#print axioms Pack104.Arch014.verified
#check Pack104.Arch015.core0
#print axioms Pack104.Arch015.core0
#check Pack104.Arch015.tested0
#print axioms Pack104.Arch015.tested0
#check Pack104.Arch015.proved
#print axioms Pack104.Arch015.proved
#check Pack104.Arch015.verified
#print axioms Pack104.Arch015.verified
#check Pack104.Arch016.core0
#print axioms Pack104.Arch016.core0
#check Pack104.Arch016.tested0
#print axioms Pack104.Arch016.tested0
#check Pack104.Arch016.proved
#print axioms Pack104.Arch016.proved
#check Pack104.Arch016.verified
#print axioms Pack104.Arch016.verified
#check Pack104.Arch017.core0
#print axioms Pack104.Arch017.core0
#check Pack104.Arch017.tested0
#print axioms Pack104.Arch017.tested0
#check Pack104.Arch017.proved
#print axioms Pack104.Arch017.proved
#check Pack104.Arch017.verified
#print axioms Pack104.Arch017.verified
#check Filter106.PieceArch01.verified
#print axioms Filter106.PieceArch01.verified
#check Pack104.Arch018.core0
#print axioms Pack104.Arch018.core0
#check Pack104.Arch018.tested0
#print axioms Pack104.Arch018.tested0
#check Pack104.Arch018.proved
#print axioms Pack104.Arch018.proved
#check Pack104.Arch018.verified
#print axioms Pack104.Arch018.verified
#check Pack104.Arch019.core0
#print axioms Pack104.Arch019.core0
#check Pack104.Arch019.tested0
#print axioms Pack104.Arch019.tested0
#check Pack104.Arch019.proved
#print axioms Pack104.Arch019.proved
#check Pack104.Arch019.verified
#print axioms Pack104.Arch019.verified
#check Pack104.Arch020.core0
#print axioms Pack104.Arch020.core0
#check Pack104.Arch020.tested0
#print axioms Pack104.Arch020.tested0
#check Pack104.Arch020.proved
#print axioms Pack104.Arch020.proved
#check Pack104.Arch020.verified
#print axioms Pack104.Arch020.verified
#check Pack104.Arch021.core0
#print axioms Pack104.Arch021.core0
#check Pack104.Arch021.tested0
#print axioms Pack104.Arch021.tested0
#check Pack104.Arch021.proved
#print axioms Pack104.Arch021.proved
#check Pack104.Arch021.verified
#print axioms Pack104.Arch021.verified
#check Pack104.Arch022.core0
#print axioms Pack104.Arch022.core0
#check Pack104.Arch022.tested0
#print axioms Pack104.Arch022.tested0
#check Pack104.Arch022.proved
#print axioms Pack104.Arch022.proved
#check Pack104.Arch022.verified
#print axioms Pack104.Arch022.verified
#check Pack104.Arch023.core0
#print axioms Pack104.Arch023.core0
#check Pack104.Arch023.tested0
#print axioms Pack104.Arch023.tested0
#check Pack104.Arch023.proved
#print axioms Pack104.Arch023.proved
#check Pack104.Arch023.verified
#print axioms Pack104.Arch023.verified
#check Pack104.Arch024.core0
#print axioms Pack104.Arch024.core0
#check Pack104.Arch024.tested0
#print axioms Pack104.Arch024.tested0
#check Pack104.Arch024.proved
#print axioms Pack104.Arch024.proved
#check Pack104.Arch024.verified
#print axioms Pack104.Arch024.verified
#check Pack104.Arch025.core0
#print axioms Pack104.Arch025.core0
#check Pack104.Arch025.tested0
#print axioms Pack104.Arch025.tested0
#check Pack104.Arch025.proved
#print axioms Pack104.Arch025.proved
#check Pack104.Arch025.verified
#print axioms Pack104.Arch025.verified
#check Pack104.Arch026.core0
#print axioms Pack104.Arch026.core0
#check Pack104.Arch026.tested0
#print axioms Pack104.Arch026.tested0
#check Pack104.Arch026.proved
#print axioms Pack104.Arch026.proved
#check Pack104.Arch026.verified
#print axioms Pack104.Arch026.verified
#check Filter106.PieceArch02.verified
#print axioms Filter106.PieceArch02.verified
#check Pack104.Arch027.core0
#print axioms Pack104.Arch027.core0
#check Pack104.Arch027.tested0
#print axioms Pack104.Arch027.tested0
#check Pack104.Arch027.proved
#print axioms Pack104.Arch027.proved
#check Pack104.Arch027.verified
#print axioms Pack104.Arch027.verified
#check Pack104.Arch028.core0
#print axioms Pack104.Arch028.core0
#check Pack104.Arch028.tested0
#print axioms Pack104.Arch028.tested0
#check Pack104.Arch028.proved
#print axioms Pack104.Arch028.proved
#check Pack104.Arch028.verified
#print axioms Pack104.Arch028.verified
#check Pack104.Arch029.core0
#print axioms Pack104.Arch029.core0
#check Pack104.Arch029.tested0
#print axioms Pack104.Arch029.tested0
#check Pack104.Arch029.proved
#print axioms Pack104.Arch029.proved
#check Pack104.Arch029.verified
#print axioms Pack104.Arch029.verified
#check Pack104.Arch030.core0
#print axioms Pack104.Arch030.core0
#check Pack104.Arch030.tested0
#print axioms Pack104.Arch030.tested0
#check Pack104.Arch030.proved
#print axioms Pack104.Arch030.proved
#check Pack104.Arch030.verified
#print axioms Pack104.Arch030.verified
#check Pack104.Arch031.core0
#print axioms Pack104.Arch031.core0
#check Pack104.Arch031.tested0
#print axioms Pack104.Arch031.tested0
#check Pack104.Arch031.proved
#print axioms Pack104.Arch031.proved
#check Pack104.Arch031.verified
#print axioms Pack104.Arch031.verified
#check Pack104.Arch032.core0
#print axioms Pack104.Arch032.core0
#check Pack104.Arch032.tested0
#print axioms Pack104.Arch032.tested0
#check Pack104.Arch032.proved
#print axioms Pack104.Arch032.proved
#check Pack104.Arch032.verified
#print axioms Pack104.Arch032.verified
#check Pack104.Arch033.core0
#print axioms Pack104.Arch033.core0
#check Pack104.Arch033.tested0
#print axioms Pack104.Arch033.tested0
#check Pack104.Arch033.proved
#print axioms Pack104.Arch033.proved
#check Pack104.Arch033.verified
#print axioms Pack104.Arch033.verified
#check Pack104.Arch034.core0
#print axioms Pack104.Arch034.core0
#check Pack104.Arch034.tested0
#print axioms Pack104.Arch034.tested0
#check Pack104.Arch034.proved
#print axioms Pack104.Arch034.proved
#check Pack104.Arch034.verified
#print axioms Pack104.Arch034.verified
#check Pack104.Arch035.core0
#print axioms Pack104.Arch035.core0
#check Pack104.Arch035.tested0
#print axioms Pack104.Arch035.tested0
#check Pack104.Arch035.proved
#print axioms Pack104.Arch035.proved
#check Pack104.Arch035.verified
#print axioms Pack104.Arch035.verified
#check Filter106.PieceArch03.verified
#print axioms Filter106.PieceArch03.verified
#check Pack104.Arch036.core0
#print axioms Pack104.Arch036.core0
#check Pack104.Arch036.tested0
#print axioms Pack104.Arch036.tested0
#check Pack104.Arch036.proved
#print axioms Pack104.Arch036.proved
#check Pack104.Arch036.verified
#print axioms Pack104.Arch036.verified
#check Pack104.Arch037.core0
#print axioms Pack104.Arch037.core0
#check Pack104.Arch037.tested0
#print axioms Pack104.Arch037.tested0
#check Pack104.Arch037.proved
#print axioms Pack104.Arch037.proved
#check Pack104.Arch037.verified
#print axioms Pack104.Arch037.verified
#check Pack104.Arch038.core0
#print axioms Pack104.Arch038.core0
#check Pack104.Arch038.tested0
#print axioms Pack104.Arch038.tested0
#check Pack104.Arch038.proved
#print axioms Pack104.Arch038.proved
#check Pack104.Arch038.verified
#print axioms Pack104.Arch038.verified
#check Pack104.Arch039.core0
#print axioms Pack104.Arch039.core0
#check Pack104.Arch039.tested0
#print axioms Pack104.Arch039.tested0
#check Pack104.Arch039.proved
#print axioms Pack104.Arch039.proved
#check Pack104.Arch039.verified
#print axioms Pack104.Arch039.verified
#check Pack104.Arch040.core0
#print axioms Pack104.Arch040.core0
#check Pack104.Arch040.tested0
#print axioms Pack104.Arch040.tested0
#check Pack104.Arch040.proved
#print axioms Pack104.Arch040.proved
#check Pack104.Arch040.verified
#print axioms Pack104.Arch040.verified
#check Pack104.Arch041.core0
#print axioms Pack104.Arch041.core0
#check Pack104.Arch041.tested0
#print axioms Pack104.Arch041.tested0
#check Pack104.Arch041.proved
#print axioms Pack104.Arch041.proved
#check Pack104.Arch041.verified
#print axioms Pack104.Arch041.verified
#check Filter106.PieceArch04.verified
#print axioms Filter106.PieceArch04.verified
#check Filter106.BookArch.verified
#print axioms Filter106.BookArch.verified
#check Pack104.Lift000.core0
#print axioms Pack104.Lift000.core0
#check Pack104.Lift000.tested0
#print axioms Pack104.Lift000.tested0
#check Pack104.Lift000.proved
#print axioms Pack104.Lift000.proved
#check Pack104.Lift000.verified
#print axioms Pack104.Lift000.verified
#check Pack104.Lift001.core0
#print axioms Pack104.Lift001.core0
#check Pack104.Lift001.tested0
#print axioms Pack104.Lift001.tested0
#check Pack104.Lift001.proved
#print axioms Pack104.Lift001.proved
#check Pack104.Lift001.verified
#print axioms Pack104.Lift001.verified
#check Pack104.Lift002.core0
#print axioms Pack104.Lift002.core0
#check Pack104.Lift002.tested0
#print axioms Pack104.Lift002.tested0
#check Pack104.Lift002.proved
#print axioms Pack104.Lift002.proved
#check Pack104.Lift002.verified
#print axioms Pack104.Lift002.verified
#check Pack104.Lift003.core0
#print axioms Pack104.Lift003.core0
#check Pack104.Lift003.tested0
#print axioms Pack104.Lift003.tested0
#check Pack104.Lift003.proved
#print axioms Pack104.Lift003.proved
#check Pack104.Lift003.verified
#print axioms Pack104.Lift003.verified
#check Pack104.Lift004.core0
#print axioms Pack104.Lift004.core0
#check Pack104.Lift004.tested0
#print axioms Pack104.Lift004.tested0
#check Pack104.Lift004.proved
#print axioms Pack104.Lift004.proved
#check Pack104.Lift004.verified
#print axioms Pack104.Lift004.verified
#check Pack104.Lift005.core0
#print axioms Pack104.Lift005.core0
#check Pack104.Lift005.tested0
#print axioms Pack104.Lift005.tested0
#check Pack104.Lift005.proved
#print axioms Pack104.Lift005.proved
#check Pack104.Lift005.verified
#print axioms Pack104.Lift005.verified
#check Pack104.Lift006.core0
#print axioms Pack104.Lift006.core0
#check Pack104.Lift006.tested0
#print axioms Pack104.Lift006.tested0
#check Pack104.Lift006.proved
#print axioms Pack104.Lift006.proved
#check Pack104.Lift006.verified
#print axioms Pack104.Lift006.verified
#check Pack104.Lift007.core0
#print axioms Pack104.Lift007.core0
#check Pack104.Lift007.tested0
#print axioms Pack104.Lift007.tested0
#check Pack104.Lift007.proved
#print axioms Pack104.Lift007.proved
#check Pack104.Lift007.verified
#print axioms Pack104.Lift007.verified
#check Pack104.Lift008.core0
#print axioms Pack104.Lift008.core0
#check Pack104.Lift008.tested0
#print axioms Pack104.Lift008.tested0
#check Pack104.Lift008.proved
#print axioms Pack104.Lift008.proved
#check Pack104.Lift008.verified
#print axioms Pack104.Lift008.verified
#check Filter106.PieceLift00.verified
#print axioms Filter106.PieceLift00.verified
#check Pack104.Lift009.core0
#print axioms Pack104.Lift009.core0
#check Pack104.Lift009.tested0
#print axioms Pack104.Lift009.tested0
#check Pack104.Lift009.proved
#print axioms Pack104.Lift009.proved
#check Pack104.Lift009.verified
#print axioms Pack104.Lift009.verified
#check Pack104.Lift010.core0
#print axioms Pack104.Lift010.core0
#check Pack104.Lift010.tested0
#print axioms Pack104.Lift010.tested0
#check Pack104.Lift010.proved
#print axioms Pack104.Lift010.proved
#check Pack104.Lift010.verified
#print axioms Pack104.Lift010.verified
#check Pack104.Lift011.core0
#print axioms Pack104.Lift011.core0
#check Pack104.Lift011.tested0
#print axioms Pack104.Lift011.tested0
#check Pack104.Lift011.proved
#print axioms Pack104.Lift011.proved
#check Pack104.Lift011.verified
#print axioms Pack104.Lift011.verified
#check Pack104.Lift012.core0
#print axioms Pack104.Lift012.core0
#check Pack104.Lift012.tested0
#print axioms Pack104.Lift012.tested0
#check Pack104.Lift012.proved
#print axioms Pack104.Lift012.proved
#check Pack104.Lift012.verified
#print axioms Pack104.Lift012.verified
#check Pack104.Lift013.core0
#print axioms Pack104.Lift013.core0
#check Pack104.Lift013.tested0
#print axioms Pack104.Lift013.tested0
#check Pack104.Lift013.proved
#print axioms Pack104.Lift013.proved
#check Pack104.Lift013.verified
#print axioms Pack104.Lift013.verified
#check Pack104.Lift014.core0
#print axioms Pack104.Lift014.core0
#check Pack104.Lift014.tested0
#print axioms Pack104.Lift014.tested0
#check Pack104.Lift014.proved
#print axioms Pack104.Lift014.proved
#check Pack104.Lift014.verified
#print axioms Pack104.Lift014.verified
#check Pack104.Lift015.core0
#print axioms Pack104.Lift015.core0
#check Pack104.Lift015.tested0
#print axioms Pack104.Lift015.tested0
#check Pack104.Lift015.proved
#print axioms Pack104.Lift015.proved
#check Pack104.Lift015.verified
#print axioms Pack104.Lift015.verified
#check Pack104.Lift016.core0
#print axioms Pack104.Lift016.core0
#check Pack104.Lift016.tested0
#print axioms Pack104.Lift016.tested0
#check Pack104.Lift016.proved
#print axioms Pack104.Lift016.proved
#check Pack104.Lift016.verified
#print axioms Pack104.Lift016.verified
#check Pack104.Lift017.core0
#print axioms Pack104.Lift017.core0
#check Pack104.Lift017.tested0
#print axioms Pack104.Lift017.tested0
#check Pack104.Lift017.proved
#print axioms Pack104.Lift017.proved
#check Pack104.Lift017.verified
#print axioms Pack104.Lift017.verified
#check Filter106.PieceLift01.verified
#print axioms Filter106.PieceLift01.verified
#check Pack104.Lift018.core0
#print axioms Pack104.Lift018.core0
#check Pack104.Lift018.tested0
#print axioms Pack104.Lift018.tested0
#check Pack104.Lift018.proved
#print axioms Pack104.Lift018.proved
#check Pack104.Lift018.verified
#print axioms Pack104.Lift018.verified
#check Pack104.Lift019.core0
#print axioms Pack104.Lift019.core0
#check Pack104.Lift019.tested0
#print axioms Pack104.Lift019.tested0
#check Pack104.Lift019.proved
#print axioms Pack104.Lift019.proved
#check Pack104.Lift019.verified
#print axioms Pack104.Lift019.verified
#check Pack104.Lift020.core0
#print axioms Pack104.Lift020.core0
#check Pack104.Lift020.tested0
#print axioms Pack104.Lift020.tested0
#check Pack104.Lift020.proved
#print axioms Pack104.Lift020.proved
#check Pack104.Lift020.verified
#print axioms Pack104.Lift020.verified
#check Pack104.Lift021.core0
#print axioms Pack104.Lift021.core0
#check Pack104.Lift021.tested0
#print axioms Pack104.Lift021.tested0
#check Pack104.Lift021.proved
#print axioms Pack104.Lift021.proved
#check Pack104.Lift021.verified
#print axioms Pack104.Lift021.verified
#check Pack104.Lift022.core0
#print axioms Pack104.Lift022.core0
#check Pack104.Lift022.tested0
#print axioms Pack104.Lift022.tested0
#check Pack104.Lift022.proved
#print axioms Pack104.Lift022.proved
#check Pack104.Lift022.verified
#print axioms Pack104.Lift022.verified
#check Pack104.Lift023.core0
#print axioms Pack104.Lift023.core0
#check Pack104.Lift023.tested0
#print axioms Pack104.Lift023.tested0
#check Pack104.Lift023.proved
#print axioms Pack104.Lift023.proved
#check Pack104.Lift023.verified
#print axioms Pack104.Lift023.verified
#check Pack104.Lift024.core0
#print axioms Pack104.Lift024.core0
#check Pack104.Lift024.tested0
#print axioms Pack104.Lift024.tested0
#check Pack104.Lift024.proved
#print axioms Pack104.Lift024.proved
#check Pack104.Lift024.verified
#print axioms Pack104.Lift024.verified
#check Pack104.Lift025.core0
#print axioms Pack104.Lift025.core0
#check Pack104.Lift025.tested0
#print axioms Pack104.Lift025.tested0
#check Pack104.Lift025.proved
#print axioms Pack104.Lift025.proved
#check Pack104.Lift025.verified
#print axioms Pack104.Lift025.verified
#check Filter106.PieceLift02.verified
#print axioms Filter106.PieceLift02.verified
#check Filter106.BookLift.verified
#print axioms Filter106.BookLift.verified
#check Pack104.Hard000.core0
#print axioms Pack104.Hard000.core0
#check Pack104.Hard000.tested0
#print axioms Pack104.Hard000.tested0
#check Pack104.Hard000.proved
#print axioms Pack104.Hard000.proved
#check Pack104.Hard000.verified
#print axioms Pack104.Hard000.verified
#check Pack104.Hard001.core0
#print axioms Pack104.Hard001.core0
#check Pack104.Hard001.tested0
#print axioms Pack104.Hard001.tested0
#check Pack104.Hard001.proved
#print axioms Pack104.Hard001.proved
#check Pack104.Hard001.verified
#print axioms Pack104.Hard001.verified
#check Pack104.Hard002.core0
#print axioms Pack104.Hard002.core0
#check Pack104.Hard002.tested0
#print axioms Pack104.Hard002.tested0
#check Pack104.Hard002.proved
#print axioms Pack104.Hard002.proved
#check Pack104.Hard002.verified
#print axioms Pack104.Hard002.verified
#check Pack104.Hard003.core0
#print axioms Pack104.Hard003.core0
#check Pack104.Hard003.tested0
#print axioms Pack104.Hard003.tested0
#check Pack104.Hard003.proved
#print axioms Pack104.Hard003.proved
#check Pack104.Hard003.verified
#print axioms Pack104.Hard003.verified
#check Pack104.Hard004.core0
#print axioms Pack104.Hard004.core0
#check Pack104.Hard004.tested0
#print axioms Pack104.Hard004.tested0
#check Pack104.Hard004.proved
#print axioms Pack104.Hard004.proved
#check Pack104.Hard004.verified
#print axioms Pack104.Hard004.verified
#check Pack104.Hard005.core0
#print axioms Pack104.Hard005.core0
#check Pack104.Hard005.tested0
#print axioms Pack104.Hard005.tested0
#check Pack104.Hard005.proved
#print axioms Pack104.Hard005.proved
#check Pack104.Hard005.verified
#print axioms Pack104.Hard005.verified
#check Pack104.Hard006.core0
#print axioms Pack104.Hard006.core0
#check Pack104.Hard006.tested0
#print axioms Pack104.Hard006.tested0
#check Pack104.Hard006.proved
#print axioms Pack104.Hard006.proved
#check Pack104.Hard006.verified
#print axioms Pack104.Hard006.verified
#check Pack104.Hard007.core0
#print axioms Pack104.Hard007.core0
#check Pack104.Hard007.tested0
#print axioms Pack104.Hard007.tested0
#check Pack104.Hard007.proved
#print axioms Pack104.Hard007.proved
#check Pack104.Hard007.verified
#print axioms Pack104.Hard007.verified
#check Pack104.Hard008.core0
#print axioms Pack104.Hard008.core0
#check Pack104.Hard008.tested0
#print axioms Pack104.Hard008.tested0
#check Pack104.Hard008.proved
#print axioms Pack104.Hard008.proved
#check Pack104.Hard008.verified
#print axioms Pack104.Hard008.verified
#check Filter106.PieceHard00.verified
#print axioms Filter106.PieceHard00.verified
#check Pack104.Hard009.core0
#print axioms Pack104.Hard009.core0
#check Pack104.Hard009.tested0
#print axioms Pack104.Hard009.tested0
#check Pack104.Hard009.proved
#print axioms Pack104.Hard009.proved
#check Pack104.Hard009.verified
#print axioms Pack104.Hard009.verified
#check Pack104.Hard010.core0
#print axioms Pack104.Hard010.core0
#check Pack104.Hard010.tested0
#print axioms Pack104.Hard010.tested0
#check Pack104.Hard010.proved
#print axioms Pack104.Hard010.proved
#check Pack104.Hard010.verified
#print axioms Pack104.Hard010.verified
#check Pack104.Hard011.core0
#print axioms Pack104.Hard011.core0
#check Pack104.Hard011.tested0
#print axioms Pack104.Hard011.tested0
#check Pack104.Hard011.proved
#print axioms Pack104.Hard011.proved
#check Pack104.Hard011.verified
#print axioms Pack104.Hard011.verified
#check Pack104.Hard012.core0
#print axioms Pack104.Hard012.core0
#check Pack104.Hard012.tested0
#print axioms Pack104.Hard012.tested0
#check Pack104.Hard012.proved
#print axioms Pack104.Hard012.proved
#check Pack104.Hard012.verified
#print axioms Pack104.Hard012.verified
#check Pack104.Hard013.core0
#print axioms Pack104.Hard013.core0
#check Pack104.Hard013.tested0
#print axioms Pack104.Hard013.tested0
#check Pack104.Hard013.proved
#print axioms Pack104.Hard013.proved
#check Pack104.Hard013.verified
#print axioms Pack104.Hard013.verified
#check Pack104.Hard014.core0
#print axioms Pack104.Hard014.core0
#check Pack104.Hard014.tested0
#print axioms Pack104.Hard014.tested0
#check Pack104.Hard014.proved
#print axioms Pack104.Hard014.proved
#check Pack104.Hard014.verified
#print axioms Pack104.Hard014.verified
#check Pack104.Hard015.core0
#print axioms Pack104.Hard015.core0
#check Pack104.Hard015.tested0
#print axioms Pack104.Hard015.tested0
#check Pack104.Hard015.proved
#print axioms Pack104.Hard015.proved
#check Pack104.Hard015.verified
#print axioms Pack104.Hard015.verified
#check Pack104.Hard016.core0
#print axioms Pack104.Hard016.core0
#check Pack104.Hard016.tested0
#print axioms Pack104.Hard016.tested0
#check Pack104.Hard016.proved
#print axioms Pack104.Hard016.proved
#check Pack104.Hard016.verified
#print axioms Pack104.Hard016.verified
#check Pack104.Hard017.core0
#print axioms Pack104.Hard017.core0
#check Pack104.Hard017.tested0
#print axioms Pack104.Hard017.tested0
#check Pack104.Hard017.proved
#print axioms Pack104.Hard017.proved
#check Pack104.Hard017.verified
#print axioms Pack104.Hard017.verified
#check Filter106.PieceHard01.verified
#print axioms Filter106.PieceHard01.verified
#check Filter106.BookHard.verified
#print axioms Filter106.BookHard.verified
#check Pack104.Extra000.core0
#print axioms Pack104.Extra000.core0
#check Pack104.Extra000.tested0
#print axioms Pack104.Extra000.tested0
#check Pack104.Extra000.core1
#print axioms Pack104.Extra000.core1
#check Pack104.Extra000.tested1
#print axioms Pack104.Extra000.tested1
#check Pack104.Extra000.core2
#print axioms Pack104.Extra000.core2
#check Pack104.Extra000.tested2
#print axioms Pack104.Extra000.tested2
#check Pack104.Extra000.core3
#print axioms Pack104.Extra000.core3
#check Pack104.Extra000.tested3
#print axioms Pack104.Extra000.tested3
#check Pack104.Extra000.proved
#print axioms Pack104.Extra000.proved
#check Pack104.Extra000.verified
#print axioms Pack104.Extra000.verified
#check Pack104.Extra001.core0
#print axioms Pack104.Extra001.core0
#check Pack104.Extra001.tested0
#print axioms Pack104.Extra001.tested0
#check Pack104.Extra001.core1
#print axioms Pack104.Extra001.core1
#check Pack104.Extra001.tested1
#print axioms Pack104.Extra001.tested1
#check Pack104.Extra001.core2
#print axioms Pack104.Extra001.core2
#check Pack104.Extra001.tested2
#print axioms Pack104.Extra001.tested2
#check Pack104.Extra001.core3
#print axioms Pack104.Extra001.core3
#check Pack104.Extra001.tested3
#print axioms Pack104.Extra001.tested3
#check Pack104.Extra001.proved
#print axioms Pack104.Extra001.proved
#check Pack104.Extra001.verified
#print axioms Pack104.Extra001.verified
#check Pack104.Extra002.core0
#print axioms Pack104.Extra002.core0
#check Pack104.Extra002.tested0
#print axioms Pack104.Extra002.tested0
#check Pack104.Extra002.core1
#print axioms Pack104.Extra002.core1
#check Pack104.Extra002.tested1
#print axioms Pack104.Extra002.tested1
#check Pack104.Extra002.core2
#print axioms Pack104.Extra002.core2
#check Pack104.Extra002.tested2
#print axioms Pack104.Extra002.tested2
#check Pack104.Extra002.core3
#print axioms Pack104.Extra002.core3
#check Pack104.Extra002.tested3
#print axioms Pack104.Extra002.tested3
#check Pack104.Extra002.proved
#print axioms Pack104.Extra002.proved
#check Pack104.Extra002.verified
#print axioms Pack104.Extra002.verified
#check Pack104.Extra003.core0
#print axioms Pack104.Extra003.core0
#check Pack104.Extra003.tested0
#print axioms Pack104.Extra003.tested0
#check Pack104.Extra003.core1
#print axioms Pack104.Extra003.core1
#check Pack104.Extra003.tested1
#print axioms Pack104.Extra003.tested1
#check Pack104.Extra003.core2
#print axioms Pack104.Extra003.core2
#check Pack104.Extra003.tested2
#print axioms Pack104.Extra003.tested2
#check Pack104.Extra003.core3
#print axioms Pack104.Extra003.core3
#check Pack104.Extra003.tested3
#print axioms Pack104.Extra003.tested3
#check Pack104.Extra003.proved
#print axioms Pack104.Extra003.proved
#check Pack104.Extra003.verified
#print axioms Pack104.Extra003.verified
#check Pack104.Extra004.core0
#print axioms Pack104.Extra004.core0
#check Pack104.Extra004.tested0
#print axioms Pack104.Extra004.tested0
#check Pack104.Extra004.core1
#print axioms Pack104.Extra004.core1
#check Pack104.Extra004.tested1
#print axioms Pack104.Extra004.tested1
#check Pack104.Extra004.core2
#print axioms Pack104.Extra004.core2
#check Pack104.Extra004.tested2
#print axioms Pack104.Extra004.tested2
#check Pack104.Extra004.core3
#print axioms Pack104.Extra004.core3
#check Pack104.Extra004.tested3
#print axioms Pack104.Extra004.tested3
#check Pack104.Extra004.proved
#print axioms Pack104.Extra004.proved
#check Pack104.Extra004.verified
#print axioms Pack104.Extra004.verified
#check Pack104.Extra005.core0
#print axioms Pack104.Extra005.core0
#check Pack104.Extra005.tested0
#print axioms Pack104.Extra005.tested0
#check Pack104.Extra005.core1
#print axioms Pack104.Extra005.core1
#check Pack104.Extra005.tested1
#print axioms Pack104.Extra005.tested1
#check Pack104.Extra005.core2
#print axioms Pack104.Extra005.core2
#check Pack104.Extra005.tested2
#print axioms Pack104.Extra005.tested2
#check Pack104.Extra005.core3
#print axioms Pack104.Extra005.core3
#check Pack104.Extra005.tested3
#print axioms Pack104.Extra005.tested3
#check Pack104.Extra005.proved
#print axioms Pack104.Extra005.proved
#check Pack104.Extra005.verified
#print axioms Pack104.Extra005.verified
#check Pack104.Extra006.core0
#print axioms Pack104.Extra006.core0
#check Pack104.Extra006.tested0
#print axioms Pack104.Extra006.tested0
#check Pack104.Extra006.core1
#print axioms Pack104.Extra006.core1
#check Pack104.Extra006.tested1
#print axioms Pack104.Extra006.tested1
#check Pack104.Extra006.core2
#print axioms Pack104.Extra006.core2
#check Pack104.Extra006.tested2
#print axioms Pack104.Extra006.tested2
#check Pack104.Extra006.core3
#print axioms Pack104.Extra006.core3
#check Pack104.Extra006.tested3
#print axioms Pack104.Extra006.tested3
#check Pack104.Extra006.proved
#print axioms Pack104.Extra006.proved
#check Pack104.Extra006.verified
#print axioms Pack104.Extra006.verified
#check Pack104.Extra007.core0
#print axioms Pack104.Extra007.core0
#check Pack104.Extra007.tested0
#print axioms Pack104.Extra007.tested0
#check Pack104.Extra007.core1
#print axioms Pack104.Extra007.core1
#check Pack104.Extra007.tested1
#print axioms Pack104.Extra007.tested1
#check Pack104.Extra007.core2
#print axioms Pack104.Extra007.core2
#check Pack104.Extra007.tested2
#print axioms Pack104.Extra007.tested2
#check Pack104.Extra007.proved
#print axioms Pack104.Extra007.proved
#check Pack104.Extra007.verified
#print axioms Pack104.Extra007.verified
#check Pack104.Extra008.core0
#print axioms Pack104.Extra008.core0
#check Pack104.Extra008.tested0
#print axioms Pack104.Extra008.tested0
#check Pack104.Extra008.core1
#print axioms Pack104.Extra008.core1
#check Pack104.Extra008.tested1
#print axioms Pack104.Extra008.tested1
#check Pack104.Extra008.core2
#print axioms Pack104.Extra008.core2
#check Pack104.Extra008.tested2
#print axioms Pack104.Extra008.tested2
#check Pack104.Extra008.proved
#print axioms Pack104.Extra008.proved
#check Pack104.Extra008.verified
#print axioms Pack104.Extra008.verified
#check Filter106.PieceExtra00.verified
#print axioms Filter106.PieceExtra00.verified
#check Pack104.Extra009.core0
#print axioms Pack104.Extra009.core0
#check Pack104.Extra009.tested0
#print axioms Pack104.Extra009.tested0
#check Pack104.Extra009.core1
#print axioms Pack104.Extra009.core1
#check Pack104.Extra009.tested1
#print axioms Pack104.Extra009.tested1
#check Pack104.Extra009.core2
#print axioms Pack104.Extra009.core2
#check Pack104.Extra009.tested2
#print axioms Pack104.Extra009.tested2
#check Pack104.Extra009.proved
#print axioms Pack104.Extra009.proved
#check Pack104.Extra009.verified
#print axioms Pack104.Extra009.verified
#check Pack104.Extra010.core0
#print axioms Pack104.Extra010.core0
#check Pack104.Extra010.tested0
#print axioms Pack104.Extra010.tested0
#check Pack104.Extra010.core1
#print axioms Pack104.Extra010.core1
#check Pack104.Extra010.tested1
#print axioms Pack104.Extra010.tested1
#check Pack104.Extra010.core2
#print axioms Pack104.Extra010.core2
#check Pack104.Extra010.tested2
#print axioms Pack104.Extra010.tested2
#check Pack104.Extra010.proved
#print axioms Pack104.Extra010.proved
#check Pack104.Extra010.verified
#print axioms Pack104.Extra010.verified
#check Pack104.Extra011.core0
#print axioms Pack104.Extra011.core0
#check Pack104.Extra011.tested0
#print axioms Pack104.Extra011.tested0
#check Pack104.Extra011.core1
#print axioms Pack104.Extra011.core1
#check Pack104.Extra011.tested1
#print axioms Pack104.Extra011.tested1
#check Pack104.Extra011.proved
#print axioms Pack104.Extra011.proved
#check Pack104.Extra011.verified
#print axioms Pack104.Extra011.verified
#check Pack104.Extra012.core0
#print axioms Pack104.Extra012.core0
#check Pack104.Extra012.tested0
#print axioms Pack104.Extra012.tested0
#check Pack104.Extra012.core1
#print axioms Pack104.Extra012.core1
#check Pack104.Extra012.tested1
#print axioms Pack104.Extra012.tested1
#check Pack104.Extra012.proved
#print axioms Pack104.Extra012.proved
#check Pack104.Extra012.verified
#print axioms Pack104.Extra012.verified
#check Pack104.Extra013.core0
#print axioms Pack104.Extra013.core0
#check Pack104.Extra013.tested0
#print axioms Pack104.Extra013.tested0
#check Pack104.Extra013.core1
#print axioms Pack104.Extra013.core1
#check Pack104.Extra013.tested1
#print axioms Pack104.Extra013.tested1
#check Pack104.Extra013.proved
#print axioms Pack104.Extra013.proved
#check Pack104.Extra013.verified
#print axioms Pack104.Extra013.verified
#check Pack104.Extra014.core0
#print axioms Pack104.Extra014.core0
#check Pack104.Extra014.tested0
#print axioms Pack104.Extra014.tested0
#check Pack104.Extra014.core1
#print axioms Pack104.Extra014.core1
#check Pack104.Extra014.tested1
#print axioms Pack104.Extra014.tested1
#check Pack104.Extra014.proved
#print axioms Pack104.Extra014.proved
#check Pack104.Extra014.verified
#print axioms Pack104.Extra014.verified
#check Pack104.Extra015.core0
#print axioms Pack104.Extra015.core0
#check Pack104.Extra015.tested0
#print axioms Pack104.Extra015.tested0
#check Pack104.Extra015.core1
#print axioms Pack104.Extra015.core1
#check Pack104.Extra015.tested1
#print axioms Pack104.Extra015.tested1
#check Pack104.Extra015.proved
#print axioms Pack104.Extra015.proved
#check Pack104.Extra015.verified
#print axioms Pack104.Extra015.verified
#check Pack104.Extra016.core0
#print axioms Pack104.Extra016.core0
#check Pack104.Extra016.tested0
#print axioms Pack104.Extra016.tested0
#check Pack104.Extra016.core1
#print axioms Pack104.Extra016.core1
#check Pack104.Extra016.tested1
#print axioms Pack104.Extra016.tested1
#check Pack104.Extra016.proved
#print axioms Pack104.Extra016.proved
#check Pack104.Extra016.verified
#print axioms Pack104.Extra016.verified
#check Pack104.Extra017.core0
#print axioms Pack104.Extra017.core0
#check Pack104.Extra017.tested0
#print axioms Pack104.Extra017.tested0
#check Pack104.Extra017.core1
#print axioms Pack104.Extra017.core1
#check Pack104.Extra017.tested1
#print axioms Pack104.Extra017.tested1
#check Pack104.Extra017.proved
#print axioms Pack104.Extra017.proved
#check Pack104.Extra017.verified
#print axioms Pack104.Extra017.verified
#check Filter106.PieceExtra01.verified
#print axioms Filter106.PieceExtra01.verified
#check Pack104.Extra018.core0
#print axioms Pack104.Extra018.core0
#check Pack104.Extra018.tested0
#print axioms Pack104.Extra018.tested0
#check Pack104.Extra018.core1
#print axioms Pack104.Extra018.core1
#check Pack104.Extra018.tested1
#print axioms Pack104.Extra018.tested1
#check Pack104.Extra018.proved
#print axioms Pack104.Extra018.proved
#check Pack104.Extra018.verified
#print axioms Pack104.Extra018.verified
#check Pack104.Extra019.core0
#print axioms Pack104.Extra019.core0
#check Pack104.Extra019.tested0
#print axioms Pack104.Extra019.tested0
#check Pack104.Extra019.core1
#print axioms Pack104.Extra019.core1
#check Pack104.Extra019.tested1
#print axioms Pack104.Extra019.tested1
#check Pack104.Extra019.proved
#print axioms Pack104.Extra019.proved
#check Pack104.Extra019.verified
#print axioms Pack104.Extra019.verified
#check Pack104.Extra020.core0
#print axioms Pack104.Extra020.core0
#check Pack104.Extra020.tested0
#print axioms Pack104.Extra020.tested0
#check Pack104.Extra020.core1
#print axioms Pack104.Extra020.core1
#check Pack104.Extra020.tested1
#print axioms Pack104.Extra020.tested1
#check Pack104.Extra020.proved
#print axioms Pack104.Extra020.proved
#check Pack104.Extra020.verified
#print axioms Pack104.Extra020.verified
#check Pack104.Extra021.core0
#print axioms Pack104.Extra021.core0
#check Pack104.Extra021.tested0
#print axioms Pack104.Extra021.tested0
#check Pack104.Extra021.core1
#print axioms Pack104.Extra021.core1
#check Pack104.Extra021.tested1
#print axioms Pack104.Extra021.tested1
#check Pack104.Extra021.proved
#print axioms Pack104.Extra021.proved
#check Pack104.Extra021.verified
#print axioms Pack104.Extra021.verified
#check Pack104.Extra022.core0
#print axioms Pack104.Extra022.core0
#check Pack104.Extra022.tested0
#print axioms Pack104.Extra022.tested0
#check Pack104.Extra022.core1
#print axioms Pack104.Extra022.core1
#check Pack104.Extra022.tested1
#print axioms Pack104.Extra022.tested1
#check Pack104.Extra022.proved
#print axioms Pack104.Extra022.proved
#check Pack104.Extra022.verified
#print axioms Pack104.Extra022.verified
#check Pack104.Extra023.core0
#print axioms Pack104.Extra023.core0
#check Pack104.Extra023.tested0
#print axioms Pack104.Extra023.tested0
#check Pack104.Extra023.core1
#print axioms Pack104.Extra023.core1
#check Pack104.Extra023.tested1
#print axioms Pack104.Extra023.tested1
#check Pack104.Extra023.proved
#print axioms Pack104.Extra023.proved
#check Pack104.Extra023.verified
#print axioms Pack104.Extra023.verified
#check Pack104.Extra024.core0
#print axioms Pack104.Extra024.core0
#check Pack104.Extra024.tested0
#print axioms Pack104.Extra024.tested0
#check Pack104.Extra024.core1
#print axioms Pack104.Extra024.core1
#check Pack104.Extra024.tested1
#print axioms Pack104.Extra024.tested1
#check Pack104.Extra024.proved
#print axioms Pack104.Extra024.proved
#check Pack104.Extra024.verified
#print axioms Pack104.Extra024.verified
#check Pack104.Extra025.core0
#print axioms Pack104.Extra025.core0
#check Pack104.Extra025.tested0
#print axioms Pack104.Extra025.tested0
#check Pack104.Extra025.proved
#print axioms Pack104.Extra025.proved
#check Pack104.Extra025.verified
#print axioms Pack104.Extra025.verified
#check Pack104.Extra026.core0
#print axioms Pack104.Extra026.core0
#check Pack104.Extra026.tested0
#print axioms Pack104.Extra026.tested0
#check Pack104.Extra026.proved
#print axioms Pack104.Extra026.proved
#check Pack104.Extra026.verified
#print axioms Pack104.Extra026.verified
#check Filter106.PieceExtra02.verified
#print axioms Filter106.PieceExtra02.verified
#check Pack104.Extra027.core0
#print axioms Pack104.Extra027.core0
#check Pack104.Extra027.tested0
#print axioms Pack104.Extra027.tested0
#check Pack104.Extra027.proved
#print axioms Pack104.Extra027.proved
#check Pack104.Extra027.verified
#print axioms Pack104.Extra027.verified
#check Pack104.Extra028.core0
#print axioms Pack104.Extra028.core0
#check Pack104.Extra028.tested0
#print axioms Pack104.Extra028.tested0
#check Pack104.Extra028.proved
#print axioms Pack104.Extra028.proved
#check Pack104.Extra028.verified
#print axioms Pack104.Extra028.verified
#check Pack104.Extra029.core0
#print axioms Pack104.Extra029.core0
#check Pack104.Extra029.tested0
#print axioms Pack104.Extra029.tested0
#check Pack104.Extra029.proved
#print axioms Pack104.Extra029.proved
#check Pack104.Extra029.verified
#print axioms Pack104.Extra029.verified
#check Pack104.Extra030.core0
#print axioms Pack104.Extra030.core0
#check Pack104.Extra030.tested0
#print axioms Pack104.Extra030.tested0
#check Pack104.Extra030.proved
#print axioms Pack104.Extra030.proved
#check Pack104.Extra030.verified
#print axioms Pack104.Extra030.verified
#check Pack104.Extra031.core0
#print axioms Pack104.Extra031.core0
#check Pack104.Extra031.tested0
#print axioms Pack104.Extra031.tested0
#check Pack104.Extra031.proved
#print axioms Pack104.Extra031.proved
#check Pack104.Extra031.verified
#print axioms Pack104.Extra031.verified
#check Pack104.Extra032.core0
#print axioms Pack104.Extra032.core0
#check Pack104.Extra032.tested0
#print axioms Pack104.Extra032.tested0
#check Pack104.Extra032.proved
#print axioms Pack104.Extra032.proved
#check Pack104.Extra032.verified
#print axioms Pack104.Extra032.verified
#check Pack104.Extra033.core0
#print axioms Pack104.Extra033.core0
#check Pack104.Extra033.tested0
#print axioms Pack104.Extra033.tested0
#check Pack104.Extra033.proved
#print axioms Pack104.Extra033.proved
#check Pack104.Extra033.verified
#print axioms Pack104.Extra033.verified
#check Pack104.Extra034.core0
#print axioms Pack104.Extra034.core0
#check Pack104.Extra034.tested0
#print axioms Pack104.Extra034.tested0
#check Pack104.Extra034.proved
#print axioms Pack104.Extra034.proved
#check Pack104.Extra034.verified
#print axioms Pack104.Extra034.verified
#check Pack104.Extra035.core0
#print axioms Pack104.Extra035.core0
#check Pack104.Extra035.tested0
#print axioms Pack104.Extra035.tested0
#check Pack104.Extra035.proved
#print axioms Pack104.Extra035.proved
#check Pack104.Extra035.verified
#print axioms Pack104.Extra035.verified
#check Filter106.PieceExtra03.verified
#print axioms Filter106.PieceExtra03.verified
#check Pack104.Extra036.core0
#print axioms Pack104.Extra036.core0
#check Pack104.Extra036.tested0
#print axioms Pack104.Extra036.tested0
#check Pack104.Extra036.proved
#print axioms Pack104.Extra036.proved
#check Pack104.Extra036.verified
#print axioms Pack104.Extra036.verified
#check Pack104.Extra037.core0
#print axioms Pack104.Extra037.core0
#check Pack104.Extra037.tested0
#print axioms Pack104.Extra037.tested0
#check Pack104.Extra037.proved
#print axioms Pack104.Extra037.proved
#check Pack104.Extra037.verified
#print axioms Pack104.Extra037.verified
#check Pack104.Extra038.core0
#print axioms Pack104.Extra038.core0
#check Pack104.Extra038.tested0
#print axioms Pack104.Extra038.tested0
#check Pack104.Extra038.proved
#print axioms Pack104.Extra038.proved
#check Pack104.Extra038.verified
#print axioms Pack104.Extra038.verified
#check Pack104.Extra039.core0
#print axioms Pack104.Extra039.core0
#check Pack104.Extra039.tested0
#print axioms Pack104.Extra039.tested0
#check Pack104.Extra039.proved
#print axioms Pack104.Extra039.proved
#check Pack104.Extra039.verified
#print axioms Pack104.Extra039.verified
#check Pack104.Extra040.core0
#print axioms Pack104.Extra040.core0
#check Pack104.Extra040.tested0
#print axioms Pack104.Extra040.tested0
#check Pack104.Extra040.proved
#print axioms Pack104.Extra040.proved
#check Pack104.Extra040.verified
#print axioms Pack104.Extra040.verified
#check Pack104.Extra041.core0
#print axioms Pack104.Extra041.core0
#check Pack104.Extra041.tested0
#print axioms Pack104.Extra041.tested0
#check Pack104.Extra041.proved
#print axioms Pack104.Extra041.proved
#check Pack104.Extra041.verified
#print axioms Pack104.Extra041.verified
#check Pack104.Extra042.core0
#print axioms Pack104.Extra042.core0
#check Pack104.Extra042.tested0
#print axioms Pack104.Extra042.tested0
#check Pack104.Extra042.proved
#print axioms Pack104.Extra042.proved
#check Pack104.Extra042.verified
#print axioms Pack104.Extra042.verified
#check Pack104.Extra043.core0
#print axioms Pack104.Extra043.core0
#check Pack104.Extra043.tested0
#print axioms Pack104.Extra043.tested0
#check Pack104.Extra043.proved
#print axioms Pack104.Extra043.proved
#check Pack104.Extra043.verified
#print axioms Pack104.Extra043.verified
#check Pack104.Extra044.core0
#print axioms Pack104.Extra044.core0
#check Pack104.Extra044.tested0
#print axioms Pack104.Extra044.tested0
#check Pack104.Extra044.proved
#print axioms Pack104.Extra044.proved
#check Pack104.Extra044.verified
#print axioms Pack104.Extra044.verified
#check Filter106.PieceExtra04.verified
#print axioms Filter106.PieceExtra04.verified
#check Pack104.Extra045.core0
#print axioms Pack104.Extra045.core0
#check Pack104.Extra045.tested0
#print axioms Pack104.Extra045.tested0
#check Pack104.Extra045.proved
#print axioms Pack104.Extra045.proved
#check Pack104.Extra045.verified
#print axioms Pack104.Extra045.verified
#check Pack104.Extra046.core0
#print axioms Pack104.Extra046.core0
#check Pack104.Extra046.tested0
#print axioms Pack104.Extra046.tested0
#check Pack104.Extra046.proved
#print axioms Pack104.Extra046.proved
#check Pack104.Extra046.verified
#print axioms Pack104.Extra046.verified
#check Pack104.Extra047.core0
#print axioms Pack104.Extra047.core0
#check Pack104.Extra047.tested0
#print axioms Pack104.Extra047.tested0
#check Pack104.Extra047.proved
#print axioms Pack104.Extra047.proved
#check Pack104.Extra047.verified
#print axioms Pack104.Extra047.verified
#check Pack104.Extra048.core0
#print axioms Pack104.Extra048.core0
#check Pack104.Extra048.tested0
#print axioms Pack104.Extra048.tested0
#check Pack104.Extra048.proved
#print axioms Pack104.Extra048.proved
#check Pack104.Extra048.verified
#print axioms Pack104.Extra048.verified
#check Pack104.Extra049.core0
#print axioms Pack104.Extra049.core0
#check Pack104.Extra049.tested0
#print axioms Pack104.Extra049.tested0
#check Pack104.Extra049.proved
#print axioms Pack104.Extra049.proved
#check Pack104.Extra049.verified
#print axioms Pack104.Extra049.verified
#check Pack104.Extra050.core0
#print axioms Pack104.Extra050.core0
#check Pack104.Extra050.tested0
#print axioms Pack104.Extra050.tested0
#check Pack104.Extra050.proved
#print axioms Pack104.Extra050.proved
#check Pack104.Extra050.verified
#print axioms Pack104.Extra050.verified
#check Pack104.Extra051.core0
#print axioms Pack104.Extra051.core0
#check Pack104.Extra051.tested0
#print axioms Pack104.Extra051.tested0
#check Pack104.Extra051.proved
#print axioms Pack104.Extra051.proved
#check Pack104.Extra051.verified
#print axioms Pack104.Extra051.verified
#check Pack104.Extra052.core0
#print axioms Pack104.Extra052.core0
#check Pack104.Extra052.tested0
#print axioms Pack104.Extra052.tested0
#check Pack104.Extra052.proved
#print axioms Pack104.Extra052.proved
#check Pack104.Extra052.verified
#print axioms Pack104.Extra052.verified
#check Pack104.Extra053.core0
#print axioms Pack104.Extra053.core0
#check Pack104.Extra053.tested0
#print axioms Pack104.Extra053.tested0
#check Pack104.Extra053.proved
#print axioms Pack104.Extra053.proved
#check Pack104.Extra053.verified
#print axioms Pack104.Extra053.verified
#check Filter106.PieceExtra05.verified
#print axioms Filter106.PieceExtra05.verified
#check Pack104.Extra054.core0
#print axioms Pack104.Extra054.core0
#check Pack104.Extra054.tested0
#print axioms Pack104.Extra054.tested0
#check Pack104.Extra054.proved
#print axioms Pack104.Extra054.proved
#check Pack104.Extra054.verified
#print axioms Pack104.Extra054.verified
#check Pack104.Extra055.core0
#print axioms Pack104.Extra055.core0
#check Pack104.Extra055.tested0
#print axioms Pack104.Extra055.tested0
#check Pack104.Extra055.proved
#print axioms Pack104.Extra055.proved
#check Pack104.Extra055.verified
#print axioms Pack104.Extra055.verified
#check Pack104.Extra056.core0
#print axioms Pack104.Extra056.core0
#check Pack104.Extra056.tested0
#print axioms Pack104.Extra056.tested0
#check Pack104.Extra056.proved
#print axioms Pack104.Extra056.proved
#check Pack104.Extra056.verified
#print axioms Pack104.Extra056.verified
#check Pack104.Extra057.core0
#print axioms Pack104.Extra057.core0
#check Pack104.Extra057.tested0
#print axioms Pack104.Extra057.tested0
#check Pack104.Extra057.proved
#print axioms Pack104.Extra057.proved
#check Pack104.Extra057.verified
#print axioms Pack104.Extra057.verified
#check Pack104.Extra058.core0
#print axioms Pack104.Extra058.core0
#check Pack104.Extra058.tested0
#print axioms Pack104.Extra058.tested0
#check Pack104.Extra058.proved
#print axioms Pack104.Extra058.proved
#check Pack104.Extra058.verified
#print axioms Pack104.Extra058.verified
#check Pack104.Extra059.core0
#print axioms Pack104.Extra059.core0
#check Pack104.Extra059.tested0
#print axioms Pack104.Extra059.tested0
#check Pack104.Extra059.proved
#print axioms Pack104.Extra059.proved
#check Pack104.Extra059.verified
#print axioms Pack104.Extra059.verified
#check Pack104.Extra060.core0
#print axioms Pack104.Extra060.core0
#check Pack104.Extra060.tested0
#print axioms Pack104.Extra060.tested0
#check Pack104.Extra060.proved
#print axioms Pack104.Extra060.proved
#check Pack104.Extra060.verified
#print axioms Pack104.Extra060.verified
#check Pack104.Extra061.core0
#print axioms Pack104.Extra061.core0
#check Pack104.Extra061.tested0
#print axioms Pack104.Extra061.tested0
#check Pack104.Extra061.proved
#print axioms Pack104.Extra061.proved
#check Pack104.Extra061.verified
#print axioms Pack104.Extra061.verified
#check Pack104.Extra062.core0
#print axioms Pack104.Extra062.core0
#check Pack104.Extra062.tested0
#print axioms Pack104.Extra062.tested0
#check Pack104.Extra062.proved
#print axioms Pack104.Extra062.proved
#check Pack104.Extra062.verified
#print axioms Pack104.Extra062.verified
#check Filter106.PieceExtra06.verified
#print axioms Filter106.PieceExtra06.verified
#check Pack104.Extra063.core0
#print axioms Pack104.Extra063.core0
#check Pack104.Extra063.tested0
#print axioms Pack104.Extra063.tested0
#check Pack104.Extra063.proved
#print axioms Pack104.Extra063.proved
#check Pack104.Extra063.verified
#print axioms Pack104.Extra063.verified
#check Pack104.Extra064.core0
#print axioms Pack104.Extra064.core0
#check Pack104.Extra064.tested0
#print axioms Pack104.Extra064.tested0
#check Pack104.Extra064.proved
#print axioms Pack104.Extra064.proved
#check Pack104.Extra064.verified
#print axioms Pack104.Extra064.verified
#check Pack104.Extra065.core0
#print axioms Pack104.Extra065.core0
#check Pack104.Extra065.tested0
#print axioms Pack104.Extra065.tested0
#check Pack104.Extra065.proved
#print axioms Pack104.Extra065.proved
#check Pack104.Extra065.verified
#print axioms Pack104.Extra065.verified
#check Pack104.Extra066.core0
#print axioms Pack104.Extra066.core0
#check Pack104.Extra066.tested0
#print axioms Pack104.Extra066.tested0
#check Pack104.Extra066.proved
#print axioms Pack104.Extra066.proved
#check Pack104.Extra066.verified
#print axioms Pack104.Extra066.verified
#check Pack104.Extra067.core0
#print axioms Pack104.Extra067.core0
#check Pack104.Extra067.tested0
#print axioms Pack104.Extra067.tested0
#check Pack104.Extra067.proved
#print axioms Pack104.Extra067.proved
#check Pack104.Extra067.verified
#print axioms Pack104.Extra067.verified
#check Filter106.PieceExtra07.verified
#print axioms Filter106.PieceExtra07.verified
#check Filter106.BookExtra.verified
#print axioms Filter106.BookExtra.verified
#check Pack104.Light000.core0
#print axioms Pack104.Light000.core0
#check Pack104.Light000.tested0
#print axioms Pack104.Light000.tested0
#check Pack104.Light000.core1
#print axioms Pack104.Light000.core1
#check Pack104.Light000.tested1
#print axioms Pack104.Light000.tested1
#check Pack104.Light000.core2
#print axioms Pack104.Light000.core2
#check Pack104.Light000.tested2
#print axioms Pack104.Light000.tested2
#check Pack104.Light000.core3
#print axioms Pack104.Light000.core3
#check Pack104.Light000.tested3
#print axioms Pack104.Light000.tested3
#check Pack104.Light000.proved
#print axioms Pack104.Light000.proved
#check Pack104.Light000.verified
#print axioms Pack104.Light000.verified
#check Pack104.Light001.core0
#print axioms Pack104.Light001.core0
#check Pack104.Light001.tested0
#print axioms Pack104.Light001.tested0
#check Pack104.Light001.core1
#print axioms Pack104.Light001.core1
#check Pack104.Light001.tested1
#print axioms Pack104.Light001.tested1
#check Pack104.Light001.core2
#print axioms Pack104.Light001.core2
#check Pack104.Light001.tested2
#print axioms Pack104.Light001.tested2
#check Pack104.Light001.core3
#print axioms Pack104.Light001.core3
#check Pack104.Light001.tested3
#print axioms Pack104.Light001.tested3
#check Pack104.Light001.proved
#print axioms Pack104.Light001.proved
#check Pack104.Light001.verified
#print axioms Pack104.Light001.verified
#check Pack104.Light002.core0
#print axioms Pack104.Light002.core0
#check Pack104.Light002.tested0
#print axioms Pack104.Light002.tested0
#check Pack104.Light002.core1
#print axioms Pack104.Light002.core1
#check Pack104.Light002.tested1
#print axioms Pack104.Light002.tested1
#check Pack104.Light002.core2
#print axioms Pack104.Light002.core2
#check Pack104.Light002.tested2
#print axioms Pack104.Light002.tested2
#check Pack104.Light002.core3
#print axioms Pack104.Light002.core3
#check Pack104.Light002.tested3
#print axioms Pack104.Light002.tested3
#check Pack104.Light002.proved
#print axioms Pack104.Light002.proved
#check Pack104.Light002.verified
#print axioms Pack104.Light002.verified
#check Pack104.Light003.core0
#print axioms Pack104.Light003.core0
#check Pack104.Light003.tested0
#print axioms Pack104.Light003.tested0
#check Pack104.Light003.core1
#print axioms Pack104.Light003.core1
#check Pack104.Light003.tested1
#print axioms Pack104.Light003.tested1
#check Pack104.Light003.core2
#print axioms Pack104.Light003.core2
#check Pack104.Light003.tested2
#print axioms Pack104.Light003.tested2
#check Pack104.Light003.core3
#print axioms Pack104.Light003.core3
#check Pack104.Light003.tested3
#print axioms Pack104.Light003.tested3
#check Pack104.Light003.proved
#print axioms Pack104.Light003.proved
#check Pack104.Light003.verified
#print axioms Pack104.Light003.verified
#check Pack104.Light004.core0
#print axioms Pack104.Light004.core0
#check Pack104.Light004.tested0
#print axioms Pack104.Light004.tested0
#check Pack104.Light004.core1
#print axioms Pack104.Light004.core1
#check Pack104.Light004.tested1
#print axioms Pack104.Light004.tested1
#check Pack104.Light004.core2
#print axioms Pack104.Light004.core2
#check Pack104.Light004.tested2
#print axioms Pack104.Light004.tested2
#check Pack104.Light004.core3
#print axioms Pack104.Light004.core3
#check Pack104.Light004.tested3
#print axioms Pack104.Light004.tested3
#check Pack104.Light004.proved
#print axioms Pack104.Light004.proved
#check Pack104.Light004.verified
#print axioms Pack104.Light004.verified
#check Pack104.Light005.core0
#print axioms Pack104.Light005.core0
#check Pack104.Light005.tested0
#print axioms Pack104.Light005.tested0
#check Pack104.Light005.core1
#print axioms Pack104.Light005.core1
#check Pack104.Light005.tested1
#print axioms Pack104.Light005.tested1
#check Pack104.Light005.core2
#print axioms Pack104.Light005.core2
#check Pack104.Light005.tested2
#print axioms Pack104.Light005.tested2
#check Pack104.Light005.core3
#print axioms Pack104.Light005.core3
#check Pack104.Light005.tested3
#print axioms Pack104.Light005.tested3
#check Pack104.Light005.proved
#print axioms Pack104.Light005.proved
#check Pack104.Light005.verified
#print axioms Pack104.Light005.verified
#check Pack104.Light006.core0
#print axioms Pack104.Light006.core0
#check Pack104.Light006.tested0
#print axioms Pack104.Light006.tested0
#check Pack104.Light006.core1
#print axioms Pack104.Light006.core1
#check Pack104.Light006.tested1
#print axioms Pack104.Light006.tested1
#check Pack104.Light006.core2
#print axioms Pack104.Light006.core2
#check Pack104.Light006.tested2
#print axioms Pack104.Light006.tested2
#check Pack104.Light006.core3
#print axioms Pack104.Light006.core3
#check Pack104.Light006.tested3
#print axioms Pack104.Light006.tested3
#check Pack104.Light006.proved
#print axioms Pack104.Light006.proved
#check Pack104.Light006.verified
#print axioms Pack104.Light006.verified
#check Pack104.Light007.core0
#print axioms Pack104.Light007.core0
#check Pack104.Light007.tested0
#print axioms Pack104.Light007.tested0
#check Pack104.Light007.core1
#print axioms Pack104.Light007.core1
#check Pack104.Light007.tested1
#print axioms Pack104.Light007.tested1
#check Pack104.Light007.core2
#print axioms Pack104.Light007.core2
#check Pack104.Light007.tested2
#print axioms Pack104.Light007.tested2
#check Pack104.Light007.core3
#print axioms Pack104.Light007.core3
#check Pack104.Light007.tested3
#print axioms Pack104.Light007.tested3
#check Pack104.Light007.proved
#print axioms Pack104.Light007.proved
#check Pack104.Light007.verified
#print axioms Pack104.Light007.verified
#check Pack104.Light008.core0
#print axioms Pack104.Light008.core0
#check Pack104.Light008.tested0
#print axioms Pack104.Light008.tested0
#check Pack104.Light008.core1
#print axioms Pack104.Light008.core1
#check Pack104.Light008.tested1
#print axioms Pack104.Light008.tested1
#check Pack104.Light008.core2
#print axioms Pack104.Light008.core2
#check Pack104.Light008.tested2
#print axioms Pack104.Light008.tested2
#check Pack104.Light008.core3
#print axioms Pack104.Light008.core3
#check Pack104.Light008.tested3
#print axioms Pack104.Light008.tested3
#check Pack104.Light008.proved
#print axioms Pack104.Light008.proved
#check Pack104.Light008.verified
#print axioms Pack104.Light008.verified
#check Filter106.PieceLight00.verified
#print axioms Filter106.PieceLight00.verified
#check Pack104.Light009.core0
#print axioms Pack104.Light009.core0
#check Pack104.Light009.tested0
#print axioms Pack104.Light009.tested0
#check Pack104.Light009.core1
#print axioms Pack104.Light009.core1
#check Pack104.Light009.tested1
#print axioms Pack104.Light009.tested1
#check Pack104.Light009.core2
#print axioms Pack104.Light009.core2
#check Pack104.Light009.tested2
#print axioms Pack104.Light009.tested2
#check Pack104.Light009.core3
#print axioms Pack104.Light009.core3
#check Pack104.Light009.tested3
#print axioms Pack104.Light009.tested3
#check Pack104.Light009.proved
#print axioms Pack104.Light009.proved
#check Pack104.Light009.verified
#print axioms Pack104.Light009.verified
#check Pack104.Light010.core0
#print axioms Pack104.Light010.core0
#check Pack104.Light010.tested0
#print axioms Pack104.Light010.tested0
#check Pack104.Light010.core1
#print axioms Pack104.Light010.core1
#check Pack104.Light010.tested1
#print axioms Pack104.Light010.tested1
#check Pack104.Light010.core2
#print axioms Pack104.Light010.core2
#check Pack104.Light010.tested2
#print axioms Pack104.Light010.tested2
#check Pack104.Light010.core3
#print axioms Pack104.Light010.core3
#check Pack104.Light010.tested3
#print axioms Pack104.Light010.tested3
#check Pack104.Light010.proved
#print axioms Pack104.Light010.proved
#check Pack104.Light010.verified
#print axioms Pack104.Light010.verified
#check Pack104.Light011.core0
#print axioms Pack104.Light011.core0
#check Pack104.Light011.tested0
#print axioms Pack104.Light011.tested0
#check Pack104.Light011.core1
#print axioms Pack104.Light011.core1
#check Pack104.Light011.tested1
#print axioms Pack104.Light011.tested1
#check Pack104.Light011.core2
#print axioms Pack104.Light011.core2
#check Pack104.Light011.tested2
#print axioms Pack104.Light011.tested2
#check Pack104.Light011.core3
#print axioms Pack104.Light011.core3
#check Pack104.Light011.tested3
#print axioms Pack104.Light011.tested3
#check Pack104.Light011.proved
#print axioms Pack104.Light011.proved
#check Pack104.Light011.verified
#print axioms Pack104.Light011.verified
#check Pack104.Light012.core0
#print axioms Pack104.Light012.core0
#check Pack104.Light012.tested0
#print axioms Pack104.Light012.tested0
#check Pack104.Light012.core1
#print axioms Pack104.Light012.core1
#check Pack104.Light012.tested1
#print axioms Pack104.Light012.tested1
#check Pack104.Light012.core2
#print axioms Pack104.Light012.core2
#check Pack104.Light012.tested2
#print axioms Pack104.Light012.tested2
#check Pack104.Light012.core3
#print axioms Pack104.Light012.core3
#check Pack104.Light012.tested3
#print axioms Pack104.Light012.tested3
#check Pack104.Light012.proved
#print axioms Pack104.Light012.proved
#check Pack104.Light012.verified
#print axioms Pack104.Light012.verified
#check Pack104.Light013.core0
#print axioms Pack104.Light013.core0
#check Pack104.Light013.tested0
#print axioms Pack104.Light013.tested0
#check Pack104.Light013.core1
#print axioms Pack104.Light013.core1
#check Pack104.Light013.tested1
#print axioms Pack104.Light013.tested1
#check Pack104.Light013.core2
#print axioms Pack104.Light013.core2
#check Pack104.Light013.tested2
#print axioms Pack104.Light013.tested2
#check Pack104.Light013.core3
#print axioms Pack104.Light013.core3
#check Pack104.Light013.tested3
#print axioms Pack104.Light013.tested3
#check Pack104.Light013.proved
#print axioms Pack104.Light013.proved
#check Pack104.Light013.verified
#print axioms Pack104.Light013.verified
#check Pack104.Light014.core0
#print axioms Pack104.Light014.core0
#check Pack104.Light014.tested0
#print axioms Pack104.Light014.tested0
#check Pack104.Light014.core1
#print axioms Pack104.Light014.core1
#check Pack104.Light014.tested1
#print axioms Pack104.Light014.tested1
#check Pack104.Light014.core2
#print axioms Pack104.Light014.core2
#check Pack104.Light014.tested2
#print axioms Pack104.Light014.tested2
#check Pack104.Light014.core3
#print axioms Pack104.Light014.core3
#check Pack104.Light014.tested3
#print axioms Pack104.Light014.tested3
#check Pack104.Light014.proved
#print axioms Pack104.Light014.proved
#check Pack104.Light014.verified
#print axioms Pack104.Light014.verified
#check Pack104.Light015.core0
#print axioms Pack104.Light015.core0
#check Pack104.Light015.tested0
#print axioms Pack104.Light015.tested0
#check Pack104.Light015.core1
#print axioms Pack104.Light015.core1
#check Pack104.Light015.tested1
#print axioms Pack104.Light015.tested1
#check Pack104.Light015.core2
#print axioms Pack104.Light015.core2
#check Pack104.Light015.tested2
#print axioms Pack104.Light015.tested2
#check Pack104.Light015.core3
#print axioms Pack104.Light015.core3
#check Pack104.Light015.tested3
#print axioms Pack104.Light015.tested3
#check Pack104.Light015.proved
#print axioms Pack104.Light015.proved
#check Pack104.Light015.verified
#print axioms Pack104.Light015.verified
#check Pack104.Light016.core0
#print axioms Pack104.Light016.core0
#check Pack104.Light016.tested0
#print axioms Pack104.Light016.tested0
#check Pack104.Light016.core1
#print axioms Pack104.Light016.core1
#check Pack104.Light016.tested1
#print axioms Pack104.Light016.tested1
#check Pack104.Light016.core2
#print axioms Pack104.Light016.core2
#check Pack104.Light016.tested2
#print axioms Pack104.Light016.tested2
#check Pack104.Light016.core3
#print axioms Pack104.Light016.core3
#check Pack104.Light016.tested3
#print axioms Pack104.Light016.tested3
#check Pack104.Light016.proved
#print axioms Pack104.Light016.proved
#check Pack104.Light016.verified
#print axioms Pack104.Light016.verified
#check Pack104.Light017.core0
#print axioms Pack104.Light017.core0
#check Pack104.Light017.tested0
#print axioms Pack104.Light017.tested0
#check Pack104.Light017.core1
#print axioms Pack104.Light017.core1
#check Pack104.Light017.tested1
#print axioms Pack104.Light017.tested1
#check Pack104.Light017.core2
#print axioms Pack104.Light017.core2
#check Pack104.Light017.tested2
#print axioms Pack104.Light017.tested2
#check Pack104.Light017.core3
#print axioms Pack104.Light017.core3
#check Pack104.Light017.tested3
#print axioms Pack104.Light017.tested3
#check Pack104.Light017.proved
#print axioms Pack104.Light017.proved
#check Pack104.Light017.verified
#print axioms Pack104.Light017.verified
#check Filter106.PieceLight01.verified
#print axioms Filter106.PieceLight01.verified
#check Pack104.Light018.core0
#print axioms Pack104.Light018.core0
#check Pack104.Light018.tested0
#print axioms Pack104.Light018.tested0
#check Pack104.Light018.core1
#print axioms Pack104.Light018.core1
#check Pack104.Light018.tested1
#print axioms Pack104.Light018.tested1
#check Pack104.Light018.core2
#print axioms Pack104.Light018.core2
#check Pack104.Light018.tested2
#print axioms Pack104.Light018.tested2
#check Pack104.Light018.core3
#print axioms Pack104.Light018.core3
#check Pack104.Light018.tested3
#print axioms Pack104.Light018.tested3
#check Pack104.Light018.proved
#print axioms Pack104.Light018.proved
#check Pack104.Light018.verified
#print axioms Pack104.Light018.verified
#check Pack104.Light019.core0
#print axioms Pack104.Light019.core0
#check Pack104.Light019.tested0
#print axioms Pack104.Light019.tested0
#check Pack104.Light019.core1
#print axioms Pack104.Light019.core1
#check Pack104.Light019.tested1
#print axioms Pack104.Light019.tested1
#check Pack104.Light019.core2
#print axioms Pack104.Light019.core2
#check Pack104.Light019.tested2
#print axioms Pack104.Light019.tested2
#check Pack104.Light019.core3
#print axioms Pack104.Light019.core3
#check Pack104.Light019.tested3
#print axioms Pack104.Light019.tested3
#check Pack104.Light019.proved
#print axioms Pack104.Light019.proved
#check Pack104.Light019.verified
#print axioms Pack104.Light019.verified
#check Pack104.Light020.core0
#print axioms Pack104.Light020.core0
#check Pack104.Light020.tested0
#print axioms Pack104.Light020.tested0
#check Pack104.Light020.core1
#print axioms Pack104.Light020.core1
#check Pack104.Light020.tested1
#print axioms Pack104.Light020.tested1
#check Pack104.Light020.core2
#print axioms Pack104.Light020.core2
#check Pack104.Light020.tested2
#print axioms Pack104.Light020.tested2
#check Pack104.Light020.core3
#print axioms Pack104.Light020.core3
#check Pack104.Light020.tested3
#print axioms Pack104.Light020.tested3
#check Pack104.Light020.proved
#print axioms Pack104.Light020.proved
#check Pack104.Light020.verified
#print axioms Pack104.Light020.verified
#check Pack104.Light021.core0
#print axioms Pack104.Light021.core0
#check Pack104.Light021.tested0
#print axioms Pack104.Light021.tested0
#check Pack104.Light021.core1
#print axioms Pack104.Light021.core1
#check Pack104.Light021.tested1
#print axioms Pack104.Light021.tested1
#check Pack104.Light021.core2
#print axioms Pack104.Light021.core2
#check Pack104.Light021.tested2
#print axioms Pack104.Light021.tested2
#check Pack104.Light021.core3
#print axioms Pack104.Light021.core3
#check Pack104.Light021.tested3
#print axioms Pack104.Light021.tested3
#check Pack104.Light021.proved
#print axioms Pack104.Light021.proved
#check Pack104.Light021.verified
#print axioms Pack104.Light021.verified
#check Pack104.Light022.core0
#print axioms Pack104.Light022.core0
#check Pack104.Light022.tested0
#print axioms Pack104.Light022.tested0
#check Pack104.Light022.core1
#print axioms Pack104.Light022.core1
#check Pack104.Light022.tested1
#print axioms Pack104.Light022.tested1
#check Pack104.Light022.core2
#print axioms Pack104.Light022.core2
#check Pack104.Light022.tested2
#print axioms Pack104.Light022.tested2
#check Pack104.Light022.core3
#print axioms Pack104.Light022.core3
#check Pack104.Light022.tested3
#print axioms Pack104.Light022.tested3
#check Pack104.Light022.proved
#print axioms Pack104.Light022.proved
#check Pack104.Light022.verified
#print axioms Pack104.Light022.verified
#check Pack104.Light023.core0
#print axioms Pack104.Light023.core0
#check Pack104.Light023.tested0
#print axioms Pack104.Light023.tested0
#check Pack104.Light023.core1
#print axioms Pack104.Light023.core1
#check Pack104.Light023.tested1
#print axioms Pack104.Light023.tested1
#check Pack104.Light023.core2
#print axioms Pack104.Light023.core2
#check Pack104.Light023.tested2
#print axioms Pack104.Light023.tested2
#check Pack104.Light023.core3
#print axioms Pack104.Light023.core3
#check Pack104.Light023.tested3
#print axioms Pack104.Light023.tested3
#check Pack104.Light023.proved
#print axioms Pack104.Light023.proved
#check Pack104.Light023.verified
#print axioms Pack104.Light023.verified
#check Pack104.Light024.core0
#print axioms Pack104.Light024.core0
#check Pack104.Light024.tested0
#print axioms Pack104.Light024.tested0
#check Pack104.Light024.core1
#print axioms Pack104.Light024.core1
#check Pack104.Light024.tested1
#print axioms Pack104.Light024.tested1
#check Pack104.Light024.core2
#print axioms Pack104.Light024.core2
#check Pack104.Light024.tested2
#print axioms Pack104.Light024.tested2
#check Pack104.Light024.core3
#print axioms Pack104.Light024.core3
#check Pack104.Light024.tested3
#print axioms Pack104.Light024.tested3
#check Pack104.Light024.proved
#print axioms Pack104.Light024.proved
#check Pack104.Light024.verified
#print axioms Pack104.Light024.verified
#check Pack104.Light025.core0
#print axioms Pack104.Light025.core0
#check Pack104.Light025.tested0
#print axioms Pack104.Light025.tested0
#check Pack104.Light025.core1
#print axioms Pack104.Light025.core1
#check Pack104.Light025.tested1
#print axioms Pack104.Light025.tested1
#check Pack104.Light025.core2
#print axioms Pack104.Light025.core2
#check Pack104.Light025.tested2
#print axioms Pack104.Light025.tested2
#check Pack104.Light025.core3
#print axioms Pack104.Light025.core3
#check Pack104.Light025.tested3
#print axioms Pack104.Light025.tested3
#check Pack104.Light025.proved
#print axioms Pack104.Light025.proved
#check Pack104.Light025.verified
#print axioms Pack104.Light025.verified
#check Pack104.Light026.core0
#print axioms Pack104.Light026.core0
#check Pack104.Light026.tested0
#print axioms Pack104.Light026.tested0
#check Pack104.Light026.core1
#print axioms Pack104.Light026.core1
#check Pack104.Light026.tested1
#print axioms Pack104.Light026.tested1
#check Pack104.Light026.core2
#print axioms Pack104.Light026.core2
#check Pack104.Light026.tested2
#print axioms Pack104.Light026.tested2
#check Pack104.Light026.core3
#print axioms Pack104.Light026.core3
#check Pack104.Light026.tested3
#print axioms Pack104.Light026.tested3
#check Pack104.Light026.proved
#print axioms Pack104.Light026.proved
#check Pack104.Light026.verified
#print axioms Pack104.Light026.verified
#check Filter106.PieceLight02.verified
#print axioms Filter106.PieceLight02.verified
#check Pack104.Light027.core0
#print axioms Pack104.Light027.core0
#check Pack104.Light027.tested0
#print axioms Pack104.Light027.tested0
#check Pack104.Light027.core1
#print axioms Pack104.Light027.core1
#check Pack104.Light027.tested1
#print axioms Pack104.Light027.tested1
#check Pack104.Light027.core2
#print axioms Pack104.Light027.core2
#check Pack104.Light027.tested2
#print axioms Pack104.Light027.tested2
#check Pack104.Light027.core3
#print axioms Pack104.Light027.core3
#check Pack104.Light027.tested3
#print axioms Pack104.Light027.tested3
#check Pack104.Light027.proved
#print axioms Pack104.Light027.proved
#check Pack104.Light027.verified
#print axioms Pack104.Light027.verified
#check Pack104.Light028.core0
#print axioms Pack104.Light028.core0
#check Pack104.Light028.tested0
#print axioms Pack104.Light028.tested0
#check Pack104.Light028.core1
#print axioms Pack104.Light028.core1
#check Pack104.Light028.tested1
#print axioms Pack104.Light028.tested1
#check Pack104.Light028.core2
#print axioms Pack104.Light028.core2
#check Pack104.Light028.tested2
#print axioms Pack104.Light028.tested2
#check Pack104.Light028.core3
#print axioms Pack104.Light028.core3
#check Pack104.Light028.tested3
#print axioms Pack104.Light028.tested3
#check Pack104.Light028.proved
#print axioms Pack104.Light028.proved
#check Pack104.Light028.verified
#print axioms Pack104.Light028.verified
#check Pack104.Light029.core0
#print axioms Pack104.Light029.core0
#check Pack104.Light029.tested0
#print axioms Pack104.Light029.tested0
#check Pack104.Light029.core1
#print axioms Pack104.Light029.core1
#check Pack104.Light029.tested1
#print axioms Pack104.Light029.tested1
#check Pack104.Light029.core2
#print axioms Pack104.Light029.core2
#check Pack104.Light029.tested2
#print axioms Pack104.Light029.tested2
#check Pack104.Light029.core3
#print axioms Pack104.Light029.core3
#check Pack104.Light029.tested3
#print axioms Pack104.Light029.tested3
#check Pack104.Light029.proved
#print axioms Pack104.Light029.proved
#check Pack104.Light029.verified
#print axioms Pack104.Light029.verified
#check Pack104.Light030.core0
#print axioms Pack104.Light030.core0
#check Pack104.Light030.tested0
#print axioms Pack104.Light030.tested0
#check Pack104.Light030.core1
#print axioms Pack104.Light030.core1
#check Pack104.Light030.tested1
#print axioms Pack104.Light030.tested1
#check Pack104.Light030.core2
#print axioms Pack104.Light030.core2
#check Pack104.Light030.tested2
#print axioms Pack104.Light030.tested2
#check Pack104.Light030.core3
#print axioms Pack104.Light030.core3
#check Pack104.Light030.tested3
#print axioms Pack104.Light030.tested3
#check Pack104.Light030.proved
#print axioms Pack104.Light030.proved
#check Pack104.Light030.verified
#print axioms Pack104.Light030.verified
#check Pack104.Light031.core0
#print axioms Pack104.Light031.core0
#check Pack104.Light031.tested0
#print axioms Pack104.Light031.tested0
#check Pack104.Light031.core1
#print axioms Pack104.Light031.core1
#check Pack104.Light031.tested1
#print axioms Pack104.Light031.tested1
#check Pack104.Light031.core2
#print axioms Pack104.Light031.core2
#check Pack104.Light031.tested2
#print axioms Pack104.Light031.tested2
#check Pack104.Light031.core3
#print axioms Pack104.Light031.core3
#check Pack104.Light031.tested3
#print axioms Pack104.Light031.tested3
#check Pack104.Light031.proved
#print axioms Pack104.Light031.proved
#check Pack104.Light031.verified
#print axioms Pack104.Light031.verified
#check Pack104.Light032.core0
#print axioms Pack104.Light032.core0
#check Pack104.Light032.tested0
#print axioms Pack104.Light032.tested0
#check Pack104.Light032.core1
#print axioms Pack104.Light032.core1
#check Pack104.Light032.tested1
#print axioms Pack104.Light032.tested1
#check Pack104.Light032.core2
#print axioms Pack104.Light032.core2
#check Pack104.Light032.tested2
#print axioms Pack104.Light032.tested2
#check Pack104.Light032.core3
#print axioms Pack104.Light032.core3
#check Pack104.Light032.tested3
#print axioms Pack104.Light032.tested3
#check Pack104.Light032.proved
#print axioms Pack104.Light032.proved
#check Pack104.Light032.verified
#print axioms Pack104.Light032.verified
#check Pack104.Light033.core0
#print axioms Pack104.Light033.core0
#check Pack104.Light033.tested0
#print axioms Pack104.Light033.tested0
#check Pack104.Light033.core1
#print axioms Pack104.Light033.core1
#check Pack104.Light033.tested1
#print axioms Pack104.Light033.tested1
#check Pack104.Light033.core2
#print axioms Pack104.Light033.core2
#check Pack104.Light033.tested2
#print axioms Pack104.Light033.tested2
#check Pack104.Light033.core3
#print axioms Pack104.Light033.core3
#check Pack104.Light033.tested3
#print axioms Pack104.Light033.tested3
#check Pack104.Light033.proved
#print axioms Pack104.Light033.proved
#check Pack104.Light033.verified
#print axioms Pack104.Light033.verified
#check Pack104.Light034.core0
#print axioms Pack104.Light034.core0
#check Pack104.Light034.tested0
#print axioms Pack104.Light034.tested0
#check Pack104.Light034.core1
#print axioms Pack104.Light034.core1
#check Pack104.Light034.tested1
#print axioms Pack104.Light034.tested1
#check Pack104.Light034.core2
#print axioms Pack104.Light034.core2
#check Pack104.Light034.tested2
#print axioms Pack104.Light034.tested2
#check Pack104.Light034.core3
#print axioms Pack104.Light034.core3
#check Pack104.Light034.tested3
#print axioms Pack104.Light034.tested3
#check Pack104.Light034.proved
#print axioms Pack104.Light034.proved
#check Pack104.Light034.verified
#print axioms Pack104.Light034.verified
#check Pack104.Light035.core0
#print axioms Pack104.Light035.core0
#check Pack104.Light035.tested0
#print axioms Pack104.Light035.tested0
#check Pack104.Light035.core1
#print axioms Pack104.Light035.core1
#check Pack104.Light035.tested1
#print axioms Pack104.Light035.tested1
#check Pack104.Light035.core2
#print axioms Pack104.Light035.core2
#check Pack104.Light035.tested2
#print axioms Pack104.Light035.tested2
#check Pack104.Light035.core3
#print axioms Pack104.Light035.core3
#check Pack104.Light035.tested3
#print axioms Pack104.Light035.tested3
#check Pack104.Light035.proved
#print axioms Pack104.Light035.proved
#check Pack104.Light035.verified
#print axioms Pack104.Light035.verified
#check Filter106.PieceLight03.verified
#print axioms Filter106.PieceLight03.verified
#check Pack104.Light036.core0
#print axioms Pack104.Light036.core0
#check Pack104.Light036.tested0
#print axioms Pack104.Light036.tested0
#check Pack104.Light036.core1
#print axioms Pack104.Light036.core1
#check Pack104.Light036.tested1
#print axioms Pack104.Light036.tested1
#check Pack104.Light036.core2
#print axioms Pack104.Light036.core2
#check Pack104.Light036.tested2
#print axioms Pack104.Light036.tested2
#check Pack104.Light036.core3
#print axioms Pack104.Light036.core3
#check Pack104.Light036.tested3
#print axioms Pack104.Light036.tested3
#check Pack104.Light036.proved
#print axioms Pack104.Light036.proved
#check Pack104.Light036.verified
#print axioms Pack104.Light036.verified
#check Pack104.Light037.core0
#print axioms Pack104.Light037.core0
#check Pack104.Light037.tested0
#print axioms Pack104.Light037.tested0
#check Pack104.Light037.core1
#print axioms Pack104.Light037.core1
#check Pack104.Light037.tested1
#print axioms Pack104.Light037.tested1
#check Pack104.Light037.core2
#print axioms Pack104.Light037.core2
#check Pack104.Light037.tested2
#print axioms Pack104.Light037.tested2
#check Pack104.Light037.core3
#print axioms Pack104.Light037.core3
#check Pack104.Light037.tested3
#print axioms Pack104.Light037.tested3
#check Pack104.Light037.proved
#print axioms Pack104.Light037.proved
#check Pack104.Light037.verified
#print axioms Pack104.Light037.verified
#check Pack104.Light038.core0
#print axioms Pack104.Light038.core0
#check Pack104.Light038.tested0
#print axioms Pack104.Light038.tested0
#check Pack104.Light038.core1
#print axioms Pack104.Light038.core1
#check Pack104.Light038.tested1
#print axioms Pack104.Light038.tested1
#check Pack104.Light038.core2
#print axioms Pack104.Light038.core2
#check Pack104.Light038.tested2
#print axioms Pack104.Light038.tested2
#check Pack104.Light038.core3
#print axioms Pack104.Light038.core3
#check Pack104.Light038.tested3
#print axioms Pack104.Light038.tested3
#check Pack104.Light038.proved
#print axioms Pack104.Light038.proved
#check Pack104.Light038.verified
#print axioms Pack104.Light038.verified
#check Pack104.Light039.core0
#print axioms Pack104.Light039.core0
#check Pack104.Light039.tested0
#print axioms Pack104.Light039.tested0
#check Pack104.Light039.core1
#print axioms Pack104.Light039.core1
#check Pack104.Light039.tested1
#print axioms Pack104.Light039.tested1
#check Pack104.Light039.core2
#print axioms Pack104.Light039.core2
#check Pack104.Light039.tested2
#print axioms Pack104.Light039.tested2
#check Pack104.Light039.core3
#print axioms Pack104.Light039.core3
#check Pack104.Light039.tested3
#print axioms Pack104.Light039.tested3
#check Pack104.Light039.proved
#print axioms Pack104.Light039.proved
#check Pack104.Light039.verified
#print axioms Pack104.Light039.verified
#check Pack104.Light040.core0
#print axioms Pack104.Light040.core0
#check Pack104.Light040.tested0
#print axioms Pack104.Light040.tested0
#check Pack104.Light040.core1
#print axioms Pack104.Light040.core1
#check Pack104.Light040.tested1
#print axioms Pack104.Light040.tested1
#check Pack104.Light040.core2
#print axioms Pack104.Light040.core2
#check Pack104.Light040.tested2
#print axioms Pack104.Light040.tested2
#check Pack104.Light040.core3
#print axioms Pack104.Light040.core3
#check Pack104.Light040.tested3
#print axioms Pack104.Light040.tested3
#check Pack104.Light040.proved
#print axioms Pack104.Light040.proved
#check Pack104.Light040.verified
#print axioms Pack104.Light040.verified
#check Pack104.Light041.core0
#print axioms Pack104.Light041.core0
#check Pack104.Light041.tested0
#print axioms Pack104.Light041.tested0
#check Pack104.Light041.core1
#print axioms Pack104.Light041.core1
#check Pack104.Light041.tested1
#print axioms Pack104.Light041.tested1
#check Pack104.Light041.core2
#print axioms Pack104.Light041.core2
#check Pack104.Light041.tested2
#print axioms Pack104.Light041.tested2
#check Pack104.Light041.core3
#print axioms Pack104.Light041.core3
#check Pack104.Light041.tested3
#print axioms Pack104.Light041.tested3
#check Pack104.Light041.proved
#print axioms Pack104.Light041.proved
#check Pack104.Light041.verified
#print axioms Pack104.Light041.verified
#check Pack104.Light042.core0
#print axioms Pack104.Light042.core0
#check Pack104.Light042.tested0
#print axioms Pack104.Light042.tested0
#check Pack104.Light042.core1
#print axioms Pack104.Light042.core1
#check Pack104.Light042.tested1
#print axioms Pack104.Light042.tested1
#check Pack104.Light042.core2
#print axioms Pack104.Light042.core2
#check Pack104.Light042.tested2
#print axioms Pack104.Light042.tested2
#check Pack104.Light042.core3
#print axioms Pack104.Light042.core3
#check Pack104.Light042.tested3
#print axioms Pack104.Light042.tested3
#check Pack104.Light042.proved
#print axioms Pack104.Light042.proved
#check Pack104.Light042.verified
#print axioms Pack104.Light042.verified
#check Pack104.Light043.core0
#print axioms Pack104.Light043.core0
#check Pack104.Light043.tested0
#print axioms Pack104.Light043.tested0
#check Pack104.Light043.core1
#print axioms Pack104.Light043.core1
#check Pack104.Light043.tested1
#print axioms Pack104.Light043.tested1
#check Pack104.Light043.core2
#print axioms Pack104.Light043.core2
#check Pack104.Light043.tested2
#print axioms Pack104.Light043.tested2
#check Pack104.Light043.core3
#print axioms Pack104.Light043.core3
#check Pack104.Light043.tested3
#print axioms Pack104.Light043.tested3
#check Pack104.Light043.proved
#print axioms Pack104.Light043.proved
#check Pack104.Light043.verified
#print axioms Pack104.Light043.verified
#check Pack104.Light044.core0
#print axioms Pack104.Light044.core0
#check Pack104.Light044.tested0
#print axioms Pack104.Light044.tested0
#check Pack104.Light044.core1
#print axioms Pack104.Light044.core1
#check Pack104.Light044.tested1
#print axioms Pack104.Light044.tested1
#check Pack104.Light044.core2
#print axioms Pack104.Light044.core2
#check Pack104.Light044.tested2
#print axioms Pack104.Light044.tested2
#check Pack104.Light044.core3
#print axioms Pack104.Light044.core3
#check Pack104.Light044.tested3
#print axioms Pack104.Light044.tested3
#check Pack104.Light044.proved
#print axioms Pack104.Light044.proved
#check Pack104.Light044.verified
#print axioms Pack104.Light044.verified
#check Filter106.PieceLight04.verified
#print axioms Filter106.PieceLight04.verified
#check Pack104.Light045.core0
#print axioms Pack104.Light045.core0
#check Pack104.Light045.tested0
#print axioms Pack104.Light045.tested0
#check Pack104.Light045.core1
#print axioms Pack104.Light045.core1
#check Pack104.Light045.tested1
#print axioms Pack104.Light045.tested1
#check Pack104.Light045.core2
#print axioms Pack104.Light045.core2
#check Pack104.Light045.tested2
#print axioms Pack104.Light045.tested2
#check Pack104.Light045.core3
#print axioms Pack104.Light045.core3
#check Pack104.Light045.tested3
#print axioms Pack104.Light045.tested3
#check Pack104.Light045.proved
#print axioms Pack104.Light045.proved
#check Pack104.Light045.verified
#print axioms Pack104.Light045.verified
#check Pack104.Light046.core0
#print axioms Pack104.Light046.core0
#check Pack104.Light046.tested0
#print axioms Pack104.Light046.tested0
#check Pack104.Light046.core1
#print axioms Pack104.Light046.core1
#check Pack104.Light046.tested1
#print axioms Pack104.Light046.tested1
#check Pack104.Light046.core2
#print axioms Pack104.Light046.core2
#check Pack104.Light046.tested2
#print axioms Pack104.Light046.tested2
#check Pack104.Light046.core3
#print axioms Pack104.Light046.core3
#check Pack104.Light046.tested3
#print axioms Pack104.Light046.tested3
#check Pack104.Light046.proved
#print axioms Pack104.Light046.proved
#check Pack104.Light046.verified
#print axioms Pack104.Light046.verified
#check Pack104.Light047.core0
#print axioms Pack104.Light047.core0
#check Pack104.Light047.tested0
#print axioms Pack104.Light047.tested0
#check Pack104.Light047.core1
#print axioms Pack104.Light047.core1
#check Pack104.Light047.tested1
#print axioms Pack104.Light047.tested1
#check Pack104.Light047.core2
#print axioms Pack104.Light047.core2
#check Pack104.Light047.tested2
#print axioms Pack104.Light047.tested2
#check Pack104.Light047.core3
#print axioms Pack104.Light047.core3
#check Pack104.Light047.tested3
#print axioms Pack104.Light047.tested3
#check Pack104.Light047.proved
#print axioms Pack104.Light047.proved
#check Pack104.Light047.verified
#print axioms Pack104.Light047.verified
#check Pack104.Light048.core0
#print axioms Pack104.Light048.core0
#check Pack104.Light048.tested0
#print axioms Pack104.Light048.tested0
#check Pack104.Light048.core1
#print axioms Pack104.Light048.core1
#check Pack104.Light048.tested1
#print axioms Pack104.Light048.tested1
#check Pack104.Light048.core2
#print axioms Pack104.Light048.core2
#check Pack104.Light048.tested2
#print axioms Pack104.Light048.tested2
#check Pack104.Light048.core3
#print axioms Pack104.Light048.core3
#check Pack104.Light048.tested3
#print axioms Pack104.Light048.tested3
#check Pack104.Light048.proved
#print axioms Pack104.Light048.proved
#check Pack104.Light048.verified
#print axioms Pack104.Light048.verified
#check Pack104.Light049.core0
#print axioms Pack104.Light049.core0
#check Pack104.Light049.tested0
#print axioms Pack104.Light049.tested0
#check Pack104.Light049.core1
#print axioms Pack104.Light049.core1
#check Pack104.Light049.tested1
#print axioms Pack104.Light049.tested1
#check Pack104.Light049.core2
#print axioms Pack104.Light049.core2
#check Pack104.Light049.tested2
#print axioms Pack104.Light049.tested2
#check Pack104.Light049.core3
#print axioms Pack104.Light049.core3
#check Pack104.Light049.tested3
#print axioms Pack104.Light049.tested3
#check Pack104.Light049.proved
#print axioms Pack104.Light049.proved
#check Pack104.Light049.verified
#print axioms Pack104.Light049.verified
#check Pack104.Light050.core0
#print axioms Pack104.Light050.core0
#check Pack104.Light050.tested0
#print axioms Pack104.Light050.tested0
#check Pack104.Light050.core1
#print axioms Pack104.Light050.core1
#check Pack104.Light050.tested1
#print axioms Pack104.Light050.tested1
#check Pack104.Light050.core2
#print axioms Pack104.Light050.core2
#check Pack104.Light050.tested2
#print axioms Pack104.Light050.tested2
#check Pack104.Light050.core3
#print axioms Pack104.Light050.core3
#check Pack104.Light050.tested3
#print axioms Pack104.Light050.tested3
#check Pack104.Light050.proved
#print axioms Pack104.Light050.proved
#check Pack104.Light050.verified
#print axioms Pack104.Light050.verified
#check Pack104.Light051.core0
#print axioms Pack104.Light051.core0
#check Pack104.Light051.tested0
#print axioms Pack104.Light051.tested0
#check Pack104.Light051.core1
#print axioms Pack104.Light051.core1
#check Pack104.Light051.tested1
#print axioms Pack104.Light051.tested1
#check Pack104.Light051.core2
#print axioms Pack104.Light051.core2
#check Pack104.Light051.tested2
#print axioms Pack104.Light051.tested2
#check Pack104.Light051.core3
#print axioms Pack104.Light051.core3
#check Pack104.Light051.tested3
#print axioms Pack104.Light051.tested3
#check Pack104.Light051.proved
#print axioms Pack104.Light051.proved
#check Pack104.Light051.verified
#print axioms Pack104.Light051.verified
#check Pack104.Light052.core0
#print axioms Pack104.Light052.core0
#check Pack104.Light052.tested0
#print axioms Pack104.Light052.tested0
#check Pack104.Light052.core1
#print axioms Pack104.Light052.core1
#check Pack104.Light052.tested1
#print axioms Pack104.Light052.tested1
#check Pack104.Light052.core2
#print axioms Pack104.Light052.core2
#check Pack104.Light052.tested2
#print axioms Pack104.Light052.tested2
#check Pack104.Light052.core3
#print axioms Pack104.Light052.core3
#check Pack104.Light052.tested3
#print axioms Pack104.Light052.tested3
#check Pack104.Light052.proved
#print axioms Pack104.Light052.proved
#check Pack104.Light052.verified
#print axioms Pack104.Light052.verified
#check Pack104.Light053.core0
#print axioms Pack104.Light053.core0
#check Pack104.Light053.tested0
#print axioms Pack104.Light053.tested0
#check Pack104.Light053.core1
#print axioms Pack104.Light053.core1
#check Pack104.Light053.tested1
#print axioms Pack104.Light053.tested1
#check Pack104.Light053.core2
#print axioms Pack104.Light053.core2
#check Pack104.Light053.tested2
#print axioms Pack104.Light053.tested2
#check Pack104.Light053.core3
#print axioms Pack104.Light053.core3
#check Pack104.Light053.tested3
#print axioms Pack104.Light053.tested3
#check Pack104.Light053.proved
#print axioms Pack104.Light053.proved
#check Pack104.Light053.verified
#print axioms Pack104.Light053.verified
#check Filter106.PieceLight05.verified
#print axioms Filter106.PieceLight05.verified
#check Pack104.Light054.core0
#print axioms Pack104.Light054.core0
#check Pack104.Light054.tested0
#print axioms Pack104.Light054.tested0
#check Pack104.Light054.core1
#print axioms Pack104.Light054.core1
#check Pack104.Light054.tested1
#print axioms Pack104.Light054.tested1
#check Pack104.Light054.core2
#print axioms Pack104.Light054.core2
#check Pack104.Light054.tested2
#print axioms Pack104.Light054.tested2
#check Pack104.Light054.core3
#print axioms Pack104.Light054.core3
#check Pack104.Light054.tested3
#print axioms Pack104.Light054.tested3
#check Pack104.Light054.proved
#print axioms Pack104.Light054.proved
#check Pack104.Light054.verified
#print axioms Pack104.Light054.verified
#check Pack104.Light055.core0
#print axioms Pack104.Light055.core0
#check Pack104.Light055.tested0
#print axioms Pack104.Light055.tested0
#check Pack104.Light055.core1
#print axioms Pack104.Light055.core1
#check Pack104.Light055.tested1
#print axioms Pack104.Light055.tested1
#check Pack104.Light055.core2
#print axioms Pack104.Light055.core2
#check Pack104.Light055.tested2
#print axioms Pack104.Light055.tested2
#check Pack104.Light055.core3
#print axioms Pack104.Light055.core3
#check Pack104.Light055.tested3
#print axioms Pack104.Light055.tested3
#check Pack104.Light055.proved
#print axioms Pack104.Light055.proved
#check Pack104.Light055.verified
#print axioms Pack104.Light055.verified
#check Pack104.Light056.core0
#print axioms Pack104.Light056.core0
#check Pack104.Light056.tested0
#print axioms Pack104.Light056.tested0
#check Pack104.Light056.core1
#print axioms Pack104.Light056.core1
#check Pack104.Light056.tested1
#print axioms Pack104.Light056.tested1
#check Pack104.Light056.core2
#print axioms Pack104.Light056.core2
#check Pack104.Light056.tested2
#print axioms Pack104.Light056.tested2
#check Pack104.Light056.core3
#print axioms Pack104.Light056.core3
#check Pack104.Light056.tested3
#print axioms Pack104.Light056.tested3
#check Pack104.Light056.proved
#print axioms Pack104.Light056.proved
#check Pack104.Light056.verified
#print axioms Pack104.Light056.verified
#check Pack104.Light057.core0
#print axioms Pack104.Light057.core0
#check Pack104.Light057.tested0
#print axioms Pack104.Light057.tested0
#check Pack104.Light057.core1
#print axioms Pack104.Light057.core1
#check Pack104.Light057.tested1
#print axioms Pack104.Light057.tested1
#check Pack104.Light057.core2
#print axioms Pack104.Light057.core2
#check Pack104.Light057.tested2
#print axioms Pack104.Light057.tested2
#check Pack104.Light057.core3
#print axioms Pack104.Light057.core3
#check Pack104.Light057.tested3
#print axioms Pack104.Light057.tested3
#check Pack104.Light057.proved
#print axioms Pack104.Light057.proved
#check Pack104.Light057.verified
#print axioms Pack104.Light057.verified
#check Pack104.Light058.core0
#print axioms Pack104.Light058.core0
#check Pack104.Light058.tested0
#print axioms Pack104.Light058.tested0
#check Pack104.Light058.core1
#print axioms Pack104.Light058.core1
#check Pack104.Light058.tested1
#print axioms Pack104.Light058.tested1
#check Pack104.Light058.core2
#print axioms Pack104.Light058.core2
#check Pack104.Light058.tested2
#print axioms Pack104.Light058.tested2
#check Pack104.Light058.core3
#print axioms Pack104.Light058.core3
#check Pack104.Light058.tested3
#print axioms Pack104.Light058.tested3
#check Pack104.Light058.proved
#print axioms Pack104.Light058.proved
#check Pack104.Light058.verified
#print axioms Pack104.Light058.verified
#check Pack104.Light059.core0
#print axioms Pack104.Light059.core0
#check Pack104.Light059.tested0
#print axioms Pack104.Light059.tested0
#check Pack104.Light059.core1
#print axioms Pack104.Light059.core1
#check Pack104.Light059.tested1
#print axioms Pack104.Light059.tested1
#check Pack104.Light059.core2
#print axioms Pack104.Light059.core2
#check Pack104.Light059.tested2
#print axioms Pack104.Light059.tested2
#check Pack104.Light059.core3
#print axioms Pack104.Light059.core3
#check Pack104.Light059.tested3
#print axioms Pack104.Light059.tested3
#check Pack104.Light059.proved
#print axioms Pack104.Light059.proved
#check Pack104.Light059.verified
#print axioms Pack104.Light059.verified
#check Pack104.Light060.core0
#print axioms Pack104.Light060.core0
#check Pack104.Light060.tested0
#print axioms Pack104.Light060.tested0
#check Pack104.Light060.core1
#print axioms Pack104.Light060.core1
#check Pack104.Light060.tested1
#print axioms Pack104.Light060.tested1
#check Pack104.Light060.core2
#print axioms Pack104.Light060.core2
#check Pack104.Light060.tested2
#print axioms Pack104.Light060.tested2
#check Pack104.Light060.core3
#print axioms Pack104.Light060.core3
#check Pack104.Light060.tested3
#print axioms Pack104.Light060.tested3
#check Pack104.Light060.proved
#print axioms Pack104.Light060.proved
#check Pack104.Light060.verified
#print axioms Pack104.Light060.verified
#check Pack104.Light061.core0
#print axioms Pack104.Light061.core0
#check Pack104.Light061.tested0
#print axioms Pack104.Light061.tested0
#check Pack104.Light061.core1
#print axioms Pack104.Light061.core1
#check Pack104.Light061.tested1
#print axioms Pack104.Light061.tested1
#check Pack104.Light061.core2
#print axioms Pack104.Light061.core2
#check Pack104.Light061.tested2
#print axioms Pack104.Light061.tested2
#check Pack104.Light061.core3
#print axioms Pack104.Light061.core3
#check Pack104.Light061.tested3
#print axioms Pack104.Light061.tested3
#check Pack104.Light061.proved
#print axioms Pack104.Light061.proved
#check Pack104.Light061.verified
#print axioms Pack104.Light061.verified
#check Pack104.Light062.core0
#print axioms Pack104.Light062.core0
#check Pack104.Light062.tested0
#print axioms Pack104.Light062.tested0
#check Pack104.Light062.core1
#print axioms Pack104.Light062.core1
#check Pack104.Light062.tested1
#print axioms Pack104.Light062.tested1
#check Pack104.Light062.core2
#print axioms Pack104.Light062.core2
#check Pack104.Light062.tested2
#print axioms Pack104.Light062.tested2
#check Pack104.Light062.core3
#print axioms Pack104.Light062.core3
#check Pack104.Light062.tested3
#print axioms Pack104.Light062.tested3
#check Pack104.Light062.proved
#print axioms Pack104.Light062.proved
#check Pack104.Light062.verified
#print axioms Pack104.Light062.verified
#check Filter106.PieceLight06.verified
#print axioms Filter106.PieceLight06.verified
#check Pack104.Light063.core0
#print axioms Pack104.Light063.core0
#check Pack104.Light063.tested0
#print axioms Pack104.Light063.tested0
#check Pack104.Light063.core1
#print axioms Pack104.Light063.core1
#check Pack104.Light063.tested1
#print axioms Pack104.Light063.tested1
#check Pack104.Light063.core2
#print axioms Pack104.Light063.core2
#check Pack104.Light063.tested2
#print axioms Pack104.Light063.tested2
#check Pack104.Light063.core3
#print axioms Pack104.Light063.core3
#check Pack104.Light063.tested3
#print axioms Pack104.Light063.tested3
#check Pack104.Light063.proved
#print axioms Pack104.Light063.proved
#check Pack104.Light063.verified
#print axioms Pack104.Light063.verified
#check Pack104.Light064.core0
#print axioms Pack104.Light064.core0
#check Pack104.Light064.tested0
#print axioms Pack104.Light064.tested0
#check Pack104.Light064.core1
#print axioms Pack104.Light064.core1
#check Pack104.Light064.tested1
#print axioms Pack104.Light064.tested1
#check Pack104.Light064.core2
#print axioms Pack104.Light064.core2
#check Pack104.Light064.tested2
#print axioms Pack104.Light064.tested2
#check Pack104.Light064.core3
#print axioms Pack104.Light064.core3
#check Pack104.Light064.tested3
#print axioms Pack104.Light064.tested3
#check Pack104.Light064.proved
#print axioms Pack104.Light064.proved
#check Pack104.Light064.verified
#print axioms Pack104.Light064.verified
#check Pack104.Light065.core0
#print axioms Pack104.Light065.core0
#check Pack104.Light065.tested0
#print axioms Pack104.Light065.tested0
#check Pack104.Light065.core1
#print axioms Pack104.Light065.core1
#check Pack104.Light065.tested1
#print axioms Pack104.Light065.tested1
#check Pack104.Light065.core2
#print axioms Pack104.Light065.core2
#check Pack104.Light065.tested2
#print axioms Pack104.Light065.tested2
#check Pack104.Light065.core3
#print axioms Pack104.Light065.core3
#check Pack104.Light065.tested3
#print axioms Pack104.Light065.tested3
#check Pack104.Light065.proved
#print axioms Pack104.Light065.proved
#check Pack104.Light065.verified
#print axioms Pack104.Light065.verified
#check Pack104.Light066.core0
#print axioms Pack104.Light066.core0
#check Pack104.Light066.tested0
#print axioms Pack104.Light066.tested0
#check Pack104.Light066.core1
#print axioms Pack104.Light066.core1
#check Pack104.Light066.tested1
#print axioms Pack104.Light066.tested1
#check Pack104.Light066.core2
#print axioms Pack104.Light066.core2
#check Pack104.Light066.tested2
#print axioms Pack104.Light066.tested2
#check Pack104.Light066.core3
#print axioms Pack104.Light066.core3
#check Pack104.Light066.tested3
#print axioms Pack104.Light066.tested3
#check Pack104.Light066.proved
#print axioms Pack104.Light066.proved
#check Pack104.Light066.verified
#print axioms Pack104.Light066.verified
#check Pack104.Light067.core0
#print axioms Pack104.Light067.core0
#check Pack104.Light067.tested0
#print axioms Pack104.Light067.tested0
#check Pack104.Light067.core1
#print axioms Pack104.Light067.core1
#check Pack104.Light067.tested1
#print axioms Pack104.Light067.tested1
#check Pack104.Light067.core2
#print axioms Pack104.Light067.core2
#check Pack104.Light067.tested2
#print axioms Pack104.Light067.tested2
#check Pack104.Light067.core3
#print axioms Pack104.Light067.core3
#check Pack104.Light067.tested3
#print axioms Pack104.Light067.tested3
#check Pack104.Light067.proved
#print axioms Pack104.Light067.proved
#check Pack104.Light067.verified
#print axioms Pack104.Light067.verified
#check Pack104.Light068.core0
#print axioms Pack104.Light068.core0
#check Pack104.Light068.tested0
#print axioms Pack104.Light068.tested0
#check Pack104.Light068.core1
#print axioms Pack104.Light068.core1
#check Pack104.Light068.tested1
#print axioms Pack104.Light068.tested1
#check Pack104.Light068.core2
#print axioms Pack104.Light068.core2
#check Pack104.Light068.tested2
#print axioms Pack104.Light068.tested2
#check Pack104.Light068.core3
#print axioms Pack104.Light068.core3
#check Pack104.Light068.tested3
#print axioms Pack104.Light068.tested3
#check Pack104.Light068.proved
#print axioms Pack104.Light068.proved
#check Pack104.Light068.verified
#print axioms Pack104.Light068.verified
#check Pack104.Light069.core0
#print axioms Pack104.Light069.core0
#check Pack104.Light069.tested0
#print axioms Pack104.Light069.tested0
#check Pack104.Light069.core1
#print axioms Pack104.Light069.core1
#check Pack104.Light069.tested1
#print axioms Pack104.Light069.tested1
#check Pack104.Light069.core2
#print axioms Pack104.Light069.core2
#check Pack104.Light069.tested2
#print axioms Pack104.Light069.tested2
#check Pack104.Light069.core3
#print axioms Pack104.Light069.core3
#check Pack104.Light069.tested3
#print axioms Pack104.Light069.tested3
#check Pack104.Light069.proved
#print axioms Pack104.Light069.proved
#check Pack104.Light069.verified
#print axioms Pack104.Light069.verified
#check Pack104.Light070.core0
#print axioms Pack104.Light070.core0
#check Pack104.Light070.tested0
#print axioms Pack104.Light070.tested0
#check Pack104.Light070.core1
#print axioms Pack104.Light070.core1
#check Pack104.Light070.tested1
#print axioms Pack104.Light070.tested1
#check Pack104.Light070.core2
#print axioms Pack104.Light070.core2
#check Pack104.Light070.tested2
#print axioms Pack104.Light070.tested2
#check Pack104.Light070.core3
#print axioms Pack104.Light070.core3
#check Pack104.Light070.tested3
#print axioms Pack104.Light070.tested3
#check Pack104.Light070.proved
#print axioms Pack104.Light070.proved
#check Pack104.Light070.verified
#print axioms Pack104.Light070.verified
#check Pack104.Light071.core0
#print axioms Pack104.Light071.core0
#check Pack104.Light071.tested0
#print axioms Pack104.Light071.tested0
#check Pack104.Light071.core1
#print axioms Pack104.Light071.core1
#check Pack104.Light071.tested1
#print axioms Pack104.Light071.tested1
#check Pack104.Light071.core2
#print axioms Pack104.Light071.core2
#check Pack104.Light071.tested2
#print axioms Pack104.Light071.tested2
#check Pack104.Light071.core3
#print axioms Pack104.Light071.core3
#check Pack104.Light071.tested3
#print axioms Pack104.Light071.tested3
#check Pack104.Light071.proved
#print axioms Pack104.Light071.proved
#check Pack104.Light071.verified
#print axioms Pack104.Light071.verified
#check Filter106.PieceLight07.verified
#print axioms Filter106.PieceLight07.verified
#check Pack104.Light072.core0
#print axioms Pack104.Light072.core0
#check Pack104.Light072.tested0
#print axioms Pack104.Light072.tested0
#check Pack104.Light072.core1
#print axioms Pack104.Light072.core1
#check Pack104.Light072.tested1
#print axioms Pack104.Light072.tested1
#check Pack104.Light072.core2
#print axioms Pack104.Light072.core2
#check Pack104.Light072.tested2
#print axioms Pack104.Light072.tested2
#check Pack104.Light072.core3
#print axioms Pack104.Light072.core3
#check Pack104.Light072.tested3
#print axioms Pack104.Light072.tested3
#check Pack104.Light072.proved
#print axioms Pack104.Light072.proved
#check Pack104.Light072.verified
#print axioms Pack104.Light072.verified
#check Pack104.Light073.core0
#print axioms Pack104.Light073.core0
#check Pack104.Light073.tested0
#print axioms Pack104.Light073.tested0
#check Pack104.Light073.core1
#print axioms Pack104.Light073.core1
#check Pack104.Light073.tested1
#print axioms Pack104.Light073.tested1
#check Pack104.Light073.core2
#print axioms Pack104.Light073.core2
#check Pack104.Light073.tested2
#print axioms Pack104.Light073.tested2
#check Pack104.Light073.core3
#print axioms Pack104.Light073.core3
#check Pack104.Light073.tested3
#print axioms Pack104.Light073.tested3
#check Pack104.Light073.proved
#print axioms Pack104.Light073.proved
#check Pack104.Light073.verified
#print axioms Pack104.Light073.verified
#check Pack104.Light074.core0
#print axioms Pack104.Light074.core0
#check Pack104.Light074.tested0
#print axioms Pack104.Light074.tested0
#check Pack104.Light074.core1
#print axioms Pack104.Light074.core1
#check Pack104.Light074.tested1
#print axioms Pack104.Light074.tested1
#check Pack104.Light074.core2
#print axioms Pack104.Light074.core2
#check Pack104.Light074.tested2
#print axioms Pack104.Light074.tested2
#check Pack104.Light074.core3
#print axioms Pack104.Light074.core3
#check Pack104.Light074.tested3
#print axioms Pack104.Light074.tested3
#check Pack104.Light074.proved
#print axioms Pack104.Light074.proved
#check Pack104.Light074.verified
#print axioms Pack104.Light074.verified
#check Pack104.Light075.core0
#print axioms Pack104.Light075.core0
#check Pack104.Light075.tested0
#print axioms Pack104.Light075.tested0
#check Pack104.Light075.core1
#print axioms Pack104.Light075.core1
#check Pack104.Light075.tested1
#print axioms Pack104.Light075.tested1
#check Pack104.Light075.core2
#print axioms Pack104.Light075.core2
#check Pack104.Light075.tested2
#print axioms Pack104.Light075.tested2
#check Pack104.Light075.core3
#print axioms Pack104.Light075.core3
#check Pack104.Light075.tested3
#print axioms Pack104.Light075.tested3
#check Pack104.Light075.proved
#print axioms Pack104.Light075.proved
#check Pack104.Light075.verified
#print axioms Pack104.Light075.verified
#check Pack104.Light076.core0
#print axioms Pack104.Light076.core0
#check Pack104.Light076.tested0
#print axioms Pack104.Light076.tested0
#check Pack104.Light076.core1
#print axioms Pack104.Light076.core1
#check Pack104.Light076.tested1
#print axioms Pack104.Light076.tested1
#check Pack104.Light076.core2
#print axioms Pack104.Light076.core2
#check Pack104.Light076.tested2
#print axioms Pack104.Light076.tested2
#check Pack104.Light076.core3
#print axioms Pack104.Light076.core3
#check Pack104.Light076.tested3
#print axioms Pack104.Light076.tested3
#check Pack104.Light076.proved
#print axioms Pack104.Light076.proved
#check Pack104.Light076.verified
#print axioms Pack104.Light076.verified
#check Pack104.Light077.core0
#print axioms Pack104.Light077.core0
#check Pack104.Light077.tested0
#print axioms Pack104.Light077.tested0
#check Pack104.Light077.core1
#print axioms Pack104.Light077.core1
#check Pack104.Light077.tested1
#print axioms Pack104.Light077.tested1
#check Pack104.Light077.core2
#print axioms Pack104.Light077.core2
#check Pack104.Light077.tested2
#print axioms Pack104.Light077.tested2
#check Pack104.Light077.core3
#print axioms Pack104.Light077.core3
#check Pack104.Light077.tested3
#print axioms Pack104.Light077.tested3
#check Pack104.Light077.proved
#print axioms Pack104.Light077.proved
#check Pack104.Light077.verified
#print axioms Pack104.Light077.verified
#check Pack104.Light078.core0
#print axioms Pack104.Light078.core0
#check Pack104.Light078.tested0
#print axioms Pack104.Light078.tested0
#check Pack104.Light078.core1
#print axioms Pack104.Light078.core1
#check Pack104.Light078.tested1
#print axioms Pack104.Light078.tested1
#check Pack104.Light078.core2
#print axioms Pack104.Light078.core2
#check Pack104.Light078.tested2
#print axioms Pack104.Light078.tested2
#check Pack104.Light078.core3
#print axioms Pack104.Light078.core3
#check Pack104.Light078.tested3
#print axioms Pack104.Light078.tested3
#check Pack104.Light078.proved
#print axioms Pack104.Light078.proved
#check Pack104.Light078.verified
#print axioms Pack104.Light078.verified
#check Pack104.Light079.core0
#print axioms Pack104.Light079.core0
#check Pack104.Light079.tested0
#print axioms Pack104.Light079.tested0
#check Pack104.Light079.core1
#print axioms Pack104.Light079.core1
#check Pack104.Light079.tested1
#print axioms Pack104.Light079.tested1
#check Pack104.Light079.core2
#print axioms Pack104.Light079.core2
#check Pack104.Light079.tested2
#print axioms Pack104.Light079.tested2
#check Pack104.Light079.core3
#print axioms Pack104.Light079.core3
#check Pack104.Light079.tested3
#print axioms Pack104.Light079.tested3
#check Pack104.Light079.proved
#print axioms Pack104.Light079.proved
#check Pack104.Light079.verified
#print axioms Pack104.Light079.verified
#check Filter106.PieceLight08.verified
#print axioms Filter106.PieceLight08.verified
#check Filter106.BookLight.verified
#print axioms Filter106.BookLight.verified
#check Pack104.Triple000.core0
#print axioms Pack104.Triple000.core0
#check Pack104.Triple000.tested0
#print axioms Pack104.Triple000.tested0
#check Pack104.Triple000.proved
#print axioms Pack104.Triple000.proved
#check Pack104.Triple000.verified
#print axioms Pack104.Triple000.verified
#check Pack104.Triple001.core0
#print axioms Pack104.Triple001.core0
#check Pack104.Triple001.tested0
#print axioms Pack104.Triple001.tested0
#check Pack104.Triple001.proved
#print axioms Pack104.Triple001.proved
#check Pack104.Triple001.verified
#print axioms Pack104.Triple001.verified
#check Pack104.Triple002.core0
#print axioms Pack104.Triple002.core0
#check Pack104.Triple002.tested0
#print axioms Pack104.Triple002.tested0
#check Pack104.Triple002.proved
#print axioms Pack104.Triple002.proved
#check Pack104.Triple002.verified
#print axioms Pack104.Triple002.verified
#check Pack104.Triple003.core0
#print axioms Pack104.Triple003.core0
#check Pack104.Triple003.tested0
#print axioms Pack104.Triple003.tested0
#check Pack104.Triple003.proved
#print axioms Pack104.Triple003.proved
#check Pack104.Triple003.verified
#print axioms Pack104.Triple003.verified
#check Pack104.Triple004.core0
#print axioms Pack104.Triple004.core0
#check Pack104.Triple004.tested0
#print axioms Pack104.Triple004.tested0
#check Pack104.Triple004.proved
#print axioms Pack104.Triple004.proved
#check Pack104.Triple004.verified
#print axioms Pack104.Triple004.verified
#check Pack104.Triple005.core0
#print axioms Pack104.Triple005.core0
#check Pack104.Triple005.tested0
#print axioms Pack104.Triple005.tested0
#check Pack104.Triple005.proved
#print axioms Pack104.Triple005.proved
#check Pack104.Triple005.verified
#print axioms Pack104.Triple005.verified
#check Pack104.Triple006.core0
#print axioms Pack104.Triple006.core0
#check Pack104.Triple006.tested0
#print axioms Pack104.Triple006.tested0
#check Pack104.Triple006.proved
#print axioms Pack104.Triple006.proved
#check Pack104.Triple006.verified
#print axioms Pack104.Triple006.verified
#check Pack104.Triple007.core0
#print axioms Pack104.Triple007.core0
#check Pack104.Triple007.tested0
#print axioms Pack104.Triple007.tested0
#check Pack104.Triple007.proved
#print axioms Pack104.Triple007.proved
#check Pack104.Triple007.verified
#print axioms Pack104.Triple007.verified
#check Pack104.Triple008.core0
#print axioms Pack104.Triple008.core0
#check Pack104.Triple008.tested0
#print axioms Pack104.Triple008.tested0
#check Pack104.Triple008.proved
#print axioms Pack104.Triple008.proved
#check Pack104.Triple008.verified
#print axioms Pack104.Triple008.verified
#check Filter106.PieceTriple00.verified
#print axioms Filter106.PieceTriple00.verified
#check Pack104.Triple009.core0
#print axioms Pack104.Triple009.core0
#check Pack104.Triple009.tested0
#print axioms Pack104.Triple009.tested0
#check Pack104.Triple009.proved
#print axioms Pack104.Triple009.proved
#check Pack104.Triple009.verified
#print axioms Pack104.Triple009.verified
#check Pack104.Triple010.core0
#print axioms Pack104.Triple010.core0
#check Pack104.Triple010.tested0
#print axioms Pack104.Triple010.tested0
#check Pack104.Triple010.proved
#print axioms Pack104.Triple010.proved
#check Pack104.Triple010.verified
#print axioms Pack104.Triple010.verified
#check Pack104.Triple011.core0
#print axioms Pack104.Triple011.core0
#check Pack104.Triple011.tested0
#print axioms Pack104.Triple011.tested0
#check Pack104.Triple011.proved
#print axioms Pack104.Triple011.proved
#check Pack104.Triple011.verified
#print axioms Pack104.Triple011.verified
#check Pack104.Triple012.core0
#print axioms Pack104.Triple012.core0
#check Pack104.Triple012.tested0
#print axioms Pack104.Triple012.tested0
#check Pack104.Triple012.proved
#print axioms Pack104.Triple012.proved
#check Pack104.Triple012.verified
#print axioms Pack104.Triple012.verified
#check Pack104.Triple013.core0
#print axioms Pack104.Triple013.core0
#check Pack104.Triple013.tested0
#print axioms Pack104.Triple013.tested0
#check Pack104.Triple013.proved
#print axioms Pack104.Triple013.proved
#check Pack104.Triple013.verified
#print axioms Pack104.Triple013.verified
#check Pack104.Triple014.core0
#print axioms Pack104.Triple014.core0
#check Pack104.Triple014.tested0
#print axioms Pack104.Triple014.tested0
#check Pack104.Triple014.proved
#print axioms Pack104.Triple014.proved
#check Pack104.Triple014.verified
#print axioms Pack104.Triple014.verified
#check Pack104.Triple015.core0
#print axioms Pack104.Triple015.core0
#check Pack104.Triple015.tested0
#print axioms Pack104.Triple015.tested0
#check Pack104.Triple015.proved
#print axioms Pack104.Triple015.proved
#check Pack104.Triple015.verified
#print axioms Pack104.Triple015.verified
#check Pack104.Triple016.core0
#print axioms Pack104.Triple016.core0
#check Pack104.Triple016.tested0
#print axioms Pack104.Triple016.tested0
#check Pack104.Triple016.proved
#print axioms Pack104.Triple016.proved
#check Pack104.Triple016.verified
#print axioms Pack104.Triple016.verified
#check Pack104.Triple017.core0
#print axioms Pack104.Triple017.core0
#check Pack104.Triple017.tested0
#print axioms Pack104.Triple017.tested0
#check Pack104.Triple017.proved
#print axioms Pack104.Triple017.proved
#check Pack104.Triple017.verified
#print axioms Pack104.Triple017.verified
#check Filter106.PieceTriple01.verified
#print axioms Filter106.PieceTriple01.verified
#check Pack104.Triple018.core0
#print axioms Pack104.Triple018.core0
#check Pack104.Triple018.tested0
#print axioms Pack104.Triple018.tested0
#check Pack104.Triple018.proved
#print axioms Pack104.Triple018.proved
#check Pack104.Triple018.verified
#print axioms Pack104.Triple018.verified
#check Pack104.Triple019.core0
#print axioms Pack104.Triple019.core0
#check Pack104.Triple019.tested0
#print axioms Pack104.Triple019.tested0
#check Pack104.Triple019.proved
#print axioms Pack104.Triple019.proved
#check Pack104.Triple019.verified
#print axioms Pack104.Triple019.verified
#check Pack104.Triple020.core0
#print axioms Pack104.Triple020.core0
#check Pack104.Triple020.tested0
#print axioms Pack104.Triple020.tested0
#check Pack104.Triple020.proved
#print axioms Pack104.Triple020.proved
#check Pack104.Triple020.verified
#print axioms Pack104.Triple020.verified
#check Pack104.Triple021.core0
#print axioms Pack104.Triple021.core0
#check Pack104.Triple021.tested0
#print axioms Pack104.Triple021.tested0
#check Pack104.Triple021.proved
#print axioms Pack104.Triple021.proved
#check Pack104.Triple021.verified
#print axioms Pack104.Triple021.verified
#check Pack104.Triple022.core0
#print axioms Pack104.Triple022.core0
#check Pack104.Triple022.tested0
#print axioms Pack104.Triple022.tested0
#check Pack104.Triple022.proved
#print axioms Pack104.Triple022.proved
#check Pack104.Triple022.verified
#print axioms Pack104.Triple022.verified
#check Pack104.Triple023.core0
#print axioms Pack104.Triple023.core0
#check Pack104.Triple023.tested0
#print axioms Pack104.Triple023.tested0
#check Pack104.Triple023.proved
#print axioms Pack104.Triple023.proved
#check Pack104.Triple023.verified
#print axioms Pack104.Triple023.verified
#check Pack104.Triple024.core0
#print axioms Pack104.Triple024.core0
#check Pack104.Triple024.tested0
#print axioms Pack104.Triple024.tested0
#check Pack104.Triple024.proved
#print axioms Pack104.Triple024.proved
#check Pack104.Triple024.verified
#print axioms Pack104.Triple024.verified
#check Pack104.Triple025.core0
#print axioms Pack104.Triple025.core0
#check Pack104.Triple025.tested0
#print axioms Pack104.Triple025.tested0
#check Pack104.Triple025.proved
#print axioms Pack104.Triple025.proved
#check Pack104.Triple025.verified
#print axioms Pack104.Triple025.verified
#check Pack104.Triple026.core0
#print axioms Pack104.Triple026.core0
#check Pack104.Triple026.tested0
#print axioms Pack104.Triple026.tested0
#check Pack104.Triple026.proved
#print axioms Pack104.Triple026.proved
#check Pack104.Triple026.verified
#print axioms Pack104.Triple026.verified
#check Filter106.PieceTriple02.verified
#print axioms Filter106.PieceTriple02.verified
#check Pack104.Triple027.core0
#print axioms Pack104.Triple027.core0
#check Pack104.Triple027.tested0
#print axioms Pack104.Triple027.tested0
#check Pack104.Triple027.proved
#print axioms Pack104.Triple027.proved
#check Pack104.Triple027.verified
#print axioms Pack104.Triple027.verified
#check Pack104.Triple028.core0
#print axioms Pack104.Triple028.core0
#check Pack104.Triple028.tested0
#print axioms Pack104.Triple028.tested0
#check Pack104.Triple028.proved
#print axioms Pack104.Triple028.proved
#check Pack104.Triple028.verified
#print axioms Pack104.Triple028.verified
#check Pack104.Triple029.core0
#print axioms Pack104.Triple029.core0
#check Pack104.Triple029.tested0
#print axioms Pack104.Triple029.tested0
#check Pack104.Triple029.proved
#print axioms Pack104.Triple029.proved
#check Pack104.Triple029.verified
#print axioms Pack104.Triple029.verified
#check Pack104.Triple030.core0
#print axioms Pack104.Triple030.core0
#check Pack104.Triple030.tested0
#print axioms Pack104.Triple030.tested0
#check Pack104.Triple030.proved
#print axioms Pack104.Triple030.proved
#check Pack104.Triple030.verified
#print axioms Pack104.Triple030.verified
#check Pack104.Triple031.core0
#print axioms Pack104.Triple031.core0
#check Pack104.Triple031.tested0
#print axioms Pack104.Triple031.tested0
#check Pack104.Triple031.proved
#print axioms Pack104.Triple031.proved
#check Pack104.Triple031.verified
#print axioms Pack104.Triple031.verified
#check Pack104.Triple032.core0
#print axioms Pack104.Triple032.core0
#check Pack104.Triple032.tested0
#print axioms Pack104.Triple032.tested0
#check Pack104.Triple032.proved
#print axioms Pack104.Triple032.proved
#check Pack104.Triple032.verified
#print axioms Pack104.Triple032.verified
#check Pack104.Triple033.core0
#print axioms Pack104.Triple033.core0
#check Pack104.Triple033.tested0
#print axioms Pack104.Triple033.tested0
#check Pack104.Triple033.proved
#print axioms Pack104.Triple033.proved
#check Pack104.Triple033.verified
#print axioms Pack104.Triple033.verified
#check Pack104.Triple034.core0
#print axioms Pack104.Triple034.core0
#check Pack104.Triple034.tested0
#print axioms Pack104.Triple034.tested0
#check Pack104.Triple034.proved
#print axioms Pack104.Triple034.proved
#check Pack104.Triple034.verified
#print axioms Pack104.Triple034.verified
#check Pack104.Triple035.core0
#print axioms Pack104.Triple035.core0
#check Pack104.Triple035.tested0
#print axioms Pack104.Triple035.tested0
#check Pack104.Triple035.proved
#print axioms Pack104.Triple035.proved
#check Pack104.Triple035.verified
#print axioms Pack104.Triple035.verified
#check Filter106.PieceTriple03.verified
#print axioms Filter106.PieceTriple03.verified
#check Pack104.Triple036.core0
#print axioms Pack104.Triple036.core0
#check Pack104.Triple036.tested0
#print axioms Pack104.Triple036.tested0
#check Pack104.Triple036.proved
#print axioms Pack104.Triple036.proved
#check Pack104.Triple036.verified
#print axioms Pack104.Triple036.verified
#check Pack104.Triple037.core0
#print axioms Pack104.Triple037.core0
#check Pack104.Triple037.tested0
#print axioms Pack104.Triple037.tested0
#check Pack104.Triple037.proved
#print axioms Pack104.Triple037.proved
#check Pack104.Triple037.verified
#print axioms Pack104.Triple037.verified
#check Pack104.Triple038.core0
#print axioms Pack104.Triple038.core0
#check Pack104.Triple038.tested0
#print axioms Pack104.Triple038.tested0
#check Pack104.Triple038.proved
#print axioms Pack104.Triple038.proved
#check Pack104.Triple038.verified
#print axioms Pack104.Triple038.verified
#check Pack104.Triple039.core0
#print axioms Pack104.Triple039.core0
#check Pack104.Triple039.tested0
#print axioms Pack104.Triple039.tested0
#check Pack104.Triple039.proved
#print axioms Pack104.Triple039.proved
#check Pack104.Triple039.verified
#print axioms Pack104.Triple039.verified
#check Pack104.Triple040.core0
#print axioms Pack104.Triple040.core0
#check Pack104.Triple040.tested0
#print axioms Pack104.Triple040.tested0
#check Pack104.Triple040.proved
#print axioms Pack104.Triple040.proved
#check Pack104.Triple040.verified
#print axioms Pack104.Triple040.verified
#check Pack104.Triple041.core0
#print axioms Pack104.Triple041.core0
#check Pack104.Triple041.tested0
#print axioms Pack104.Triple041.tested0
#check Pack104.Triple041.proved
#print axioms Pack104.Triple041.proved
#check Pack104.Triple041.verified
#print axioms Pack104.Triple041.verified
#check Pack104.Triple042.core0
#print axioms Pack104.Triple042.core0
#check Pack104.Triple042.tested0
#print axioms Pack104.Triple042.tested0
#check Pack104.Triple042.proved
#print axioms Pack104.Triple042.proved
#check Pack104.Triple042.verified
#print axioms Pack104.Triple042.verified
#check Pack104.Triple043.core0
#print axioms Pack104.Triple043.core0
#check Pack104.Triple043.tested0
#print axioms Pack104.Triple043.tested0
#check Pack104.Triple043.proved
#print axioms Pack104.Triple043.proved
#check Pack104.Triple043.verified
#print axioms Pack104.Triple043.verified
#check Pack104.Triple044.core0
#print axioms Pack104.Triple044.core0
#check Pack104.Triple044.tested0
#print axioms Pack104.Triple044.tested0
#check Pack104.Triple044.proved
#print axioms Pack104.Triple044.proved
#check Pack104.Triple044.verified
#print axioms Pack104.Triple044.verified
#check Filter106.PieceTriple04.verified
#print axioms Filter106.PieceTriple04.verified
#check Pack104.Triple045.core0
#print axioms Pack104.Triple045.core0
#check Pack104.Triple045.tested0
#print axioms Pack104.Triple045.tested0
#check Pack104.Triple045.proved
#print axioms Pack104.Triple045.proved
#check Pack104.Triple045.verified
#print axioms Pack104.Triple045.verified
#check Pack104.Triple046.core0
#print axioms Pack104.Triple046.core0
#check Pack104.Triple046.tested0
#print axioms Pack104.Triple046.tested0
#check Pack104.Triple046.proved
#print axioms Pack104.Triple046.proved
#check Pack104.Triple046.verified
#print axioms Pack104.Triple046.verified
#check Pack104.Triple047.core0
#print axioms Pack104.Triple047.core0
#check Pack104.Triple047.tested0
#print axioms Pack104.Triple047.tested0
#check Pack104.Triple047.proved
#print axioms Pack104.Triple047.proved
#check Pack104.Triple047.verified
#print axioms Pack104.Triple047.verified
#check Pack104.Triple048.core0
#print axioms Pack104.Triple048.core0
#check Pack104.Triple048.tested0
#print axioms Pack104.Triple048.tested0
#check Pack104.Triple048.proved
#print axioms Pack104.Triple048.proved
#check Pack104.Triple048.verified
#print axioms Pack104.Triple048.verified
#check Pack104.Triple049.core0
#print axioms Pack104.Triple049.core0
#check Pack104.Triple049.tested0
#print axioms Pack104.Triple049.tested0
#check Pack104.Triple049.proved
#print axioms Pack104.Triple049.proved
#check Pack104.Triple049.verified
#print axioms Pack104.Triple049.verified
#check Pack104.Triple050.core0
#print axioms Pack104.Triple050.core0
#check Pack104.Triple050.tested0
#print axioms Pack104.Triple050.tested0
#check Pack104.Triple050.proved
#print axioms Pack104.Triple050.proved
#check Pack104.Triple050.verified
#print axioms Pack104.Triple050.verified
#check Pack104.Triple051.core0
#print axioms Pack104.Triple051.core0
#check Pack104.Triple051.tested0
#print axioms Pack104.Triple051.tested0
#check Pack104.Triple051.proved
#print axioms Pack104.Triple051.proved
#check Pack104.Triple051.verified
#print axioms Pack104.Triple051.verified
#check Pack104.Triple052.core0
#print axioms Pack104.Triple052.core0
#check Pack104.Triple052.tested0
#print axioms Pack104.Triple052.tested0
#check Pack104.Triple052.proved
#print axioms Pack104.Triple052.proved
#check Pack104.Triple052.verified
#print axioms Pack104.Triple052.verified
#check Pack104.Triple053.core0
#print axioms Pack104.Triple053.core0
#check Pack104.Triple053.tested0
#print axioms Pack104.Triple053.tested0
#check Pack104.Triple053.proved
#print axioms Pack104.Triple053.proved
#check Pack104.Triple053.verified
#print axioms Pack104.Triple053.verified
#check Filter106.PieceTriple05.verified
#print axioms Filter106.PieceTriple05.verified
#check Pack104.Triple054.core0
#print axioms Pack104.Triple054.core0
#check Pack104.Triple054.tested0
#print axioms Pack104.Triple054.tested0
#check Pack104.Triple054.proved
#print axioms Pack104.Triple054.proved
#check Pack104.Triple054.verified
#print axioms Pack104.Triple054.verified
#check Pack104.Triple055.core0
#print axioms Pack104.Triple055.core0
#check Pack104.Triple055.tested0
#print axioms Pack104.Triple055.tested0
#check Pack104.Triple055.proved
#print axioms Pack104.Triple055.proved
#check Pack104.Triple055.verified
#print axioms Pack104.Triple055.verified
#check Pack104.Triple056.core0
#print axioms Pack104.Triple056.core0
#check Pack104.Triple056.tested0
#print axioms Pack104.Triple056.tested0
#check Pack104.Triple056.proved
#print axioms Pack104.Triple056.proved
#check Pack104.Triple056.verified
#print axioms Pack104.Triple056.verified
#check Pack104.Triple057.core0
#print axioms Pack104.Triple057.core0
#check Pack104.Triple057.tested0
#print axioms Pack104.Triple057.tested0
#check Pack104.Triple057.proved
#print axioms Pack104.Triple057.proved
#check Pack104.Triple057.verified
#print axioms Pack104.Triple057.verified
#check Pack104.Triple058.core0
#print axioms Pack104.Triple058.core0
#check Pack104.Triple058.tested0
#print axioms Pack104.Triple058.tested0
#check Pack104.Triple058.proved
#print axioms Pack104.Triple058.proved
#check Pack104.Triple058.verified
#print axioms Pack104.Triple058.verified
#check Pack104.Triple059.core0
#print axioms Pack104.Triple059.core0
#check Pack104.Triple059.tested0
#print axioms Pack104.Triple059.tested0
#check Pack104.Triple059.proved
#print axioms Pack104.Triple059.proved
#check Pack104.Triple059.verified
#print axioms Pack104.Triple059.verified
#check Pack104.Triple060.core0
#print axioms Pack104.Triple060.core0
#check Pack104.Triple060.tested0
#print axioms Pack104.Triple060.tested0
#check Pack104.Triple060.proved
#print axioms Pack104.Triple060.proved
#check Pack104.Triple060.verified
#print axioms Pack104.Triple060.verified
#check Pack104.Triple061.core0
#print axioms Pack104.Triple061.core0
#check Pack104.Triple061.tested0
#print axioms Pack104.Triple061.tested0
#check Pack104.Triple061.proved
#print axioms Pack104.Triple061.proved
#check Pack104.Triple061.verified
#print axioms Pack104.Triple061.verified
#check Pack104.Triple062.core0
#print axioms Pack104.Triple062.core0
#check Pack104.Triple062.tested0
#print axioms Pack104.Triple062.tested0
#check Pack104.Triple062.proved
#print axioms Pack104.Triple062.proved
#check Pack104.Triple062.verified
#print axioms Pack104.Triple062.verified
#check Filter106.PieceTriple06.verified
#print axioms Filter106.PieceTriple06.verified
#check Pack104.Triple063.core0
#print axioms Pack104.Triple063.core0
#check Pack104.Triple063.tested0
#print axioms Pack104.Triple063.tested0
#check Pack104.Triple063.proved
#print axioms Pack104.Triple063.proved
#check Pack104.Triple063.verified
#print axioms Pack104.Triple063.verified
#check Pack104.Triple064.core0
#print axioms Pack104.Triple064.core0
#check Pack104.Triple064.tested0
#print axioms Pack104.Triple064.tested0
#check Pack104.Triple064.proved
#print axioms Pack104.Triple064.proved
#check Pack104.Triple064.verified
#print axioms Pack104.Triple064.verified
#check Pack104.Triple065.core0
#print axioms Pack104.Triple065.core0
#check Pack104.Triple065.tested0
#print axioms Pack104.Triple065.tested0
#check Pack104.Triple065.proved
#print axioms Pack104.Triple065.proved
#check Pack104.Triple065.verified
#print axioms Pack104.Triple065.verified
#check Pack104.Triple066.core0
#print axioms Pack104.Triple066.core0
#check Pack104.Triple066.tested0
#print axioms Pack104.Triple066.tested0
#check Pack104.Triple066.proved
#print axioms Pack104.Triple066.proved
#check Pack104.Triple066.verified
#print axioms Pack104.Triple066.verified
#check Pack104.Triple067.core0
#print axioms Pack104.Triple067.core0
#check Pack104.Triple067.tested0
#print axioms Pack104.Triple067.tested0
#check Pack104.Triple067.proved
#print axioms Pack104.Triple067.proved
#check Pack104.Triple067.verified
#print axioms Pack104.Triple067.verified
#check Pack104.Triple068.core0
#print axioms Pack104.Triple068.core0
#check Pack104.Triple068.tested0
#print axioms Pack104.Triple068.tested0
#check Pack104.Triple068.proved
#print axioms Pack104.Triple068.proved
#check Pack104.Triple068.verified
#print axioms Pack104.Triple068.verified
#check Pack104.Triple069.core0
#print axioms Pack104.Triple069.core0
#check Pack104.Triple069.tested0
#print axioms Pack104.Triple069.tested0
#check Pack104.Triple069.proved
#print axioms Pack104.Triple069.proved
#check Pack104.Triple069.verified
#print axioms Pack104.Triple069.verified
#check Pack104.Triple070.core0
#print axioms Pack104.Triple070.core0
#check Pack104.Triple070.tested0
#print axioms Pack104.Triple070.tested0
#check Pack104.Triple070.proved
#print axioms Pack104.Triple070.proved
#check Pack104.Triple070.verified
#print axioms Pack104.Triple070.verified
#check Pack104.Triple071.core0
#print axioms Pack104.Triple071.core0
#check Pack104.Triple071.tested0
#print axioms Pack104.Triple071.tested0
#check Pack104.Triple071.proved
#print axioms Pack104.Triple071.proved
#check Pack104.Triple071.verified
#print axioms Pack104.Triple071.verified
#check Filter106.PieceTriple07.verified
#print axioms Filter106.PieceTriple07.verified
#check Pack104.Triple072.core0
#print axioms Pack104.Triple072.core0
#check Pack104.Triple072.tested0
#print axioms Pack104.Triple072.tested0
#check Pack104.Triple072.proved
#print axioms Pack104.Triple072.proved
#check Pack104.Triple072.verified
#print axioms Pack104.Triple072.verified
#check Pack104.Triple073.core0
#print axioms Pack104.Triple073.core0
#check Pack104.Triple073.tested0
#print axioms Pack104.Triple073.tested0
#check Pack104.Triple073.proved
#print axioms Pack104.Triple073.proved
#check Pack104.Triple073.verified
#print axioms Pack104.Triple073.verified
#check Pack104.Triple074.core0
#print axioms Pack104.Triple074.core0
#check Pack104.Triple074.tested0
#print axioms Pack104.Triple074.tested0
#check Pack104.Triple074.proved
#print axioms Pack104.Triple074.proved
#check Pack104.Triple074.verified
#print axioms Pack104.Triple074.verified
#check Pack104.Triple075.core0
#print axioms Pack104.Triple075.core0
#check Pack104.Triple075.tested0
#print axioms Pack104.Triple075.tested0
#check Pack104.Triple075.proved
#print axioms Pack104.Triple075.proved
#check Pack104.Triple075.verified
#print axioms Pack104.Triple075.verified
#check Pack104.Triple076.core0
#print axioms Pack104.Triple076.core0
#check Pack104.Triple076.tested0
#print axioms Pack104.Triple076.tested0
#check Pack104.Triple076.proved
#print axioms Pack104.Triple076.proved
#check Pack104.Triple076.verified
#print axioms Pack104.Triple076.verified
#check Pack104.Triple077.core0
#print axioms Pack104.Triple077.core0
#check Pack104.Triple077.tested0
#print axioms Pack104.Triple077.tested0
#check Pack104.Triple077.proved
#print axioms Pack104.Triple077.proved
#check Pack104.Triple077.verified
#print axioms Pack104.Triple077.verified
#check Pack104.Triple078.core0
#print axioms Pack104.Triple078.core0
#check Pack104.Triple078.tested0
#print axioms Pack104.Triple078.tested0
#check Pack104.Triple078.proved
#print axioms Pack104.Triple078.proved
#check Pack104.Triple078.verified
#print axioms Pack104.Triple078.verified
#check Pack104.Triple079.core0
#print axioms Pack104.Triple079.core0
#check Pack104.Triple079.tested0
#print axioms Pack104.Triple079.tested0
#check Pack104.Triple079.proved
#print axioms Pack104.Triple079.proved
#check Pack104.Triple079.verified
#print axioms Pack104.Triple079.verified
#check Pack104.Triple080.core0
#print axioms Pack104.Triple080.core0
#check Pack104.Triple080.tested0
#print axioms Pack104.Triple080.tested0
#check Pack104.Triple080.proved
#print axioms Pack104.Triple080.proved
#check Pack104.Triple080.verified
#print axioms Pack104.Triple080.verified
#check Filter106.PieceTriple08.verified
#print axioms Filter106.PieceTriple08.verified
#check Pack104.Triple081.core0
#print axioms Pack104.Triple081.core0
#check Pack104.Triple081.tested0
#print axioms Pack104.Triple081.tested0
#check Pack104.Triple081.proved
#print axioms Pack104.Triple081.proved
#check Pack104.Triple081.verified
#print axioms Pack104.Triple081.verified
#check Pack104.Triple082.core0
#print axioms Pack104.Triple082.core0
#check Pack104.Triple082.tested0
#print axioms Pack104.Triple082.tested0
#check Pack104.Triple082.proved
#print axioms Pack104.Triple082.proved
#check Pack104.Triple082.verified
#print axioms Pack104.Triple082.verified
#check Pack104.Triple083.core0
#print axioms Pack104.Triple083.core0
#check Pack104.Triple083.tested0
#print axioms Pack104.Triple083.tested0
#check Pack104.Triple083.proved
#print axioms Pack104.Triple083.proved
#check Pack104.Triple083.verified
#print axioms Pack104.Triple083.verified
#check Filter106.PieceTriple09.verified
#print axioms Filter106.PieceTriple09.verified
#check Filter106.BookTriple.verified
#print axioms Filter106.BookTriple.verified
#check Pack104.Surge000.core0
#print axioms Pack104.Surge000.core0
#check Pack104.Surge000.tested0
#print axioms Pack104.Surge000.tested0
#check Pack104.Surge000.core1
#print axioms Pack104.Surge000.core1
#check Pack104.Surge000.tested1
#print axioms Pack104.Surge000.tested1
#check Pack104.Surge000.core2
#print axioms Pack104.Surge000.core2
#check Pack104.Surge000.tested2
#print axioms Pack104.Surge000.tested2
#check Pack104.Surge000.core3
#print axioms Pack104.Surge000.core3
#check Pack104.Surge000.tested3
#print axioms Pack104.Surge000.tested3
#check Pack104.Surge000.proved
#print axioms Pack104.Surge000.proved
#check Pack104.Surge000.verified
#print axioms Pack104.Surge000.verified
#check Pack104.Surge001.core0
#print axioms Pack104.Surge001.core0
#check Pack104.Surge001.tested0
#print axioms Pack104.Surge001.tested0
#check Pack104.Surge001.core1
#print axioms Pack104.Surge001.core1
#check Pack104.Surge001.tested1
#print axioms Pack104.Surge001.tested1
#check Pack104.Surge001.core2
#print axioms Pack104.Surge001.core2
#check Pack104.Surge001.tested2
#print axioms Pack104.Surge001.tested2
#check Pack104.Surge001.core3
#print axioms Pack104.Surge001.core3
#check Pack104.Surge001.tested3
#print axioms Pack104.Surge001.tested3
#check Pack104.Surge001.proved
#print axioms Pack104.Surge001.proved
#check Pack104.Surge001.verified
#print axioms Pack104.Surge001.verified
#check Pack104.Surge002.core0
#print axioms Pack104.Surge002.core0
#check Pack104.Surge002.tested0
#print axioms Pack104.Surge002.tested0
#check Pack104.Surge002.core1
#print axioms Pack104.Surge002.core1
#check Pack104.Surge002.tested1
#print axioms Pack104.Surge002.tested1
#check Pack104.Surge002.core2
#print axioms Pack104.Surge002.core2
#check Pack104.Surge002.tested2
#print axioms Pack104.Surge002.tested2
#check Pack104.Surge002.core3
#print axioms Pack104.Surge002.core3
#check Pack104.Surge002.tested3
#print axioms Pack104.Surge002.tested3
#check Pack104.Surge002.proved
#print axioms Pack104.Surge002.proved
#check Pack104.Surge002.verified
#print axioms Pack104.Surge002.verified
#check Pack104.Surge003.core0
#print axioms Pack104.Surge003.core0
#check Pack104.Surge003.tested0
#print axioms Pack104.Surge003.tested0
#check Pack104.Surge003.core1
#print axioms Pack104.Surge003.core1
#check Pack104.Surge003.tested1
#print axioms Pack104.Surge003.tested1
#check Pack104.Surge003.core2
#print axioms Pack104.Surge003.core2
#check Pack104.Surge003.tested2
#print axioms Pack104.Surge003.tested2
#check Pack104.Surge003.core3
#print axioms Pack104.Surge003.core3
#check Pack104.Surge003.tested3
#print axioms Pack104.Surge003.tested3
#check Pack104.Surge003.proved
#print axioms Pack104.Surge003.proved
#check Pack104.Surge003.verified
#print axioms Pack104.Surge003.verified
#check Pack104.Surge004.core0
#print axioms Pack104.Surge004.core0
#check Pack104.Surge004.tested0
#print axioms Pack104.Surge004.tested0
#check Pack104.Surge004.core1
#print axioms Pack104.Surge004.core1
#check Pack104.Surge004.tested1
#print axioms Pack104.Surge004.tested1
#check Pack104.Surge004.core2
#print axioms Pack104.Surge004.core2
#check Pack104.Surge004.tested2
#print axioms Pack104.Surge004.tested2
#check Pack104.Surge004.core3
#print axioms Pack104.Surge004.core3
#check Pack104.Surge004.tested3
#print axioms Pack104.Surge004.tested3
#check Pack104.Surge004.proved
#print axioms Pack104.Surge004.proved
#check Pack104.Surge004.verified
#print axioms Pack104.Surge004.verified
#check Pack104.Surge005.core0
#print axioms Pack104.Surge005.core0
#check Pack104.Surge005.tested0
#print axioms Pack104.Surge005.tested0
#check Pack104.Surge005.core1
#print axioms Pack104.Surge005.core1
#check Pack104.Surge005.tested1
#print axioms Pack104.Surge005.tested1
#check Pack104.Surge005.core2
#print axioms Pack104.Surge005.core2
#check Pack104.Surge005.tested2
#print axioms Pack104.Surge005.tested2
#check Pack104.Surge005.core3
#print axioms Pack104.Surge005.core3
#check Pack104.Surge005.tested3
#print axioms Pack104.Surge005.tested3
#check Pack104.Surge005.proved
#print axioms Pack104.Surge005.proved
#check Pack104.Surge005.verified
#print axioms Pack104.Surge005.verified
#check Pack104.Surge006.core0
#print axioms Pack104.Surge006.core0
#check Pack104.Surge006.tested0
#print axioms Pack104.Surge006.tested0
#check Pack104.Surge006.core1
#print axioms Pack104.Surge006.core1
#check Pack104.Surge006.tested1
#print axioms Pack104.Surge006.tested1
#check Pack104.Surge006.core2
#print axioms Pack104.Surge006.core2
#check Pack104.Surge006.tested2
#print axioms Pack104.Surge006.tested2
#check Pack104.Surge006.proved
#print axioms Pack104.Surge006.proved
#check Pack104.Surge006.verified
#print axioms Pack104.Surge006.verified
#check Pack104.Surge007.core0
#print axioms Pack104.Surge007.core0
#check Pack104.Surge007.tested0
#print axioms Pack104.Surge007.tested0
#check Pack104.Surge007.core1
#print axioms Pack104.Surge007.core1
#check Pack104.Surge007.tested1
#print axioms Pack104.Surge007.tested1
#check Pack104.Surge007.core2
#print axioms Pack104.Surge007.core2
#check Pack104.Surge007.tested2
#print axioms Pack104.Surge007.tested2
#check Pack104.Surge007.proved
#print axioms Pack104.Surge007.proved
#check Pack104.Surge007.verified
#print axioms Pack104.Surge007.verified
#check Pack104.Surge008.core0
#print axioms Pack104.Surge008.core0
#check Pack104.Surge008.tested0
#print axioms Pack104.Surge008.tested0
#check Pack104.Surge008.core1
#print axioms Pack104.Surge008.core1
#check Pack104.Surge008.tested1
#print axioms Pack104.Surge008.tested1
#check Pack104.Surge008.core2
#print axioms Pack104.Surge008.core2
#check Pack104.Surge008.tested2
#print axioms Pack104.Surge008.tested2
#check Pack104.Surge008.proved
#print axioms Pack104.Surge008.proved
#check Pack104.Surge008.verified
#print axioms Pack104.Surge008.verified
#check Filter106.PieceSurge00.verified
#print axioms Filter106.PieceSurge00.verified
#check Pack104.Surge009.core0
#print axioms Pack104.Surge009.core0
#check Pack104.Surge009.tested0
#print axioms Pack104.Surge009.tested0
#check Pack104.Surge009.core1
#print axioms Pack104.Surge009.core1
#check Pack104.Surge009.tested1
#print axioms Pack104.Surge009.tested1
#check Pack104.Surge009.core2
#print axioms Pack104.Surge009.core2
#check Pack104.Surge009.tested2
#print axioms Pack104.Surge009.tested2
#check Pack104.Surge009.proved
#print axioms Pack104.Surge009.proved
#check Pack104.Surge009.verified
#print axioms Pack104.Surge009.verified
#check Pack104.Surge010.core0
#print axioms Pack104.Surge010.core0
#check Pack104.Surge010.tested0
#print axioms Pack104.Surge010.tested0
#check Pack104.Surge010.core1
#print axioms Pack104.Surge010.core1
#check Pack104.Surge010.tested1
#print axioms Pack104.Surge010.tested1
#check Pack104.Surge010.core2
#print axioms Pack104.Surge010.core2
#check Pack104.Surge010.tested2
#print axioms Pack104.Surge010.tested2
#check Pack104.Surge010.proved
#print axioms Pack104.Surge010.proved
#check Pack104.Surge010.verified
#print axioms Pack104.Surge010.verified
#check Pack104.Surge011.core0
#print axioms Pack104.Surge011.core0
#check Pack104.Surge011.tested0
#print axioms Pack104.Surge011.tested0
#check Pack104.Surge011.core1
#print axioms Pack104.Surge011.core1
#check Pack104.Surge011.tested1
#print axioms Pack104.Surge011.tested1
#check Pack104.Surge011.core2
#print axioms Pack104.Surge011.core2
#check Pack104.Surge011.tested2
#print axioms Pack104.Surge011.tested2
#check Pack104.Surge011.proved
#print axioms Pack104.Surge011.proved
#check Pack104.Surge011.verified
#print axioms Pack104.Surge011.verified
#check Pack104.Surge012.core0
#print axioms Pack104.Surge012.core0
#check Pack104.Surge012.tested0
#print axioms Pack104.Surge012.tested0
#check Pack104.Surge012.core1
#print axioms Pack104.Surge012.core1
#check Pack104.Surge012.tested1
#print axioms Pack104.Surge012.tested1
#check Pack104.Surge012.core2
#print axioms Pack104.Surge012.core2
#check Pack104.Surge012.tested2
#print axioms Pack104.Surge012.tested2
#check Pack104.Surge012.proved
#print axioms Pack104.Surge012.proved
#check Pack104.Surge012.verified
#print axioms Pack104.Surge012.verified
#check Pack104.Surge013.core0
#print axioms Pack104.Surge013.core0
#check Pack104.Surge013.tested0
#print axioms Pack104.Surge013.tested0
#check Pack104.Surge013.core1
#print axioms Pack104.Surge013.core1
#check Pack104.Surge013.tested1
#print axioms Pack104.Surge013.tested1
#check Pack104.Surge013.core2
#print axioms Pack104.Surge013.core2
#check Pack104.Surge013.tested2
#print axioms Pack104.Surge013.tested2
#check Pack104.Surge013.proved
#print axioms Pack104.Surge013.proved
#check Pack104.Surge013.verified
#print axioms Pack104.Surge013.verified
#check Pack104.Surge014.core0
#print axioms Pack104.Surge014.core0
#check Pack104.Surge014.tested0
#print axioms Pack104.Surge014.tested0
#check Pack104.Surge014.core1
#print axioms Pack104.Surge014.core1
#check Pack104.Surge014.tested1
#print axioms Pack104.Surge014.tested1
#check Pack104.Surge014.core2
#print axioms Pack104.Surge014.core2
#check Pack104.Surge014.tested2
#print axioms Pack104.Surge014.tested2
#check Pack104.Surge014.proved
#print axioms Pack104.Surge014.proved
#check Pack104.Surge014.verified
#print axioms Pack104.Surge014.verified
#check Pack104.Surge015.core0
#print axioms Pack104.Surge015.core0
#check Pack104.Surge015.tested0
#print axioms Pack104.Surge015.tested0
#check Pack104.Surge015.core1
#print axioms Pack104.Surge015.core1
#check Pack104.Surge015.tested1
#print axioms Pack104.Surge015.tested1
#check Pack104.Surge015.core2
#print axioms Pack104.Surge015.core2
#check Pack104.Surge015.tested2
#print axioms Pack104.Surge015.tested2
#check Pack104.Surge015.proved
#print axioms Pack104.Surge015.proved
#check Pack104.Surge015.verified
#print axioms Pack104.Surge015.verified
#check Pack104.Surge016.core0
#print axioms Pack104.Surge016.core0
#check Pack104.Surge016.tested0
#print axioms Pack104.Surge016.tested0
#check Pack104.Surge016.core1
#print axioms Pack104.Surge016.core1
#check Pack104.Surge016.tested1
#print axioms Pack104.Surge016.tested1
#check Pack104.Surge016.core2
#print axioms Pack104.Surge016.core2
#check Pack104.Surge016.tested2
#print axioms Pack104.Surge016.tested2
#check Pack104.Surge016.proved
#print axioms Pack104.Surge016.proved
#check Pack104.Surge016.verified
#print axioms Pack104.Surge016.verified
#check Pack104.Surge017.core0
#print axioms Pack104.Surge017.core0
#check Pack104.Surge017.tested0
#print axioms Pack104.Surge017.tested0
#check Pack104.Surge017.core1
#print axioms Pack104.Surge017.core1
#check Pack104.Surge017.tested1
#print axioms Pack104.Surge017.tested1
#check Pack104.Surge017.proved
#print axioms Pack104.Surge017.proved
#check Pack104.Surge017.verified
#print axioms Pack104.Surge017.verified
#check Filter106.PieceSurge01.verified
#print axioms Filter106.PieceSurge01.verified
#check Pack104.Surge018.core0
#print axioms Pack104.Surge018.core0
#check Pack104.Surge018.tested0
#print axioms Pack104.Surge018.tested0
#check Pack104.Surge018.core1
#print axioms Pack104.Surge018.core1
#check Pack104.Surge018.tested1
#print axioms Pack104.Surge018.tested1
#check Pack104.Surge018.proved
#print axioms Pack104.Surge018.proved
#check Pack104.Surge018.verified
#print axioms Pack104.Surge018.verified
#check Pack104.Surge019.core0
#print axioms Pack104.Surge019.core0
#check Pack104.Surge019.tested0
#print axioms Pack104.Surge019.tested0
#check Pack104.Surge019.core1
#print axioms Pack104.Surge019.core1
#check Pack104.Surge019.tested1
#print axioms Pack104.Surge019.tested1
#check Pack104.Surge019.proved
#print axioms Pack104.Surge019.proved
#check Pack104.Surge019.verified
#print axioms Pack104.Surge019.verified
#check Pack104.Surge020.core0
#print axioms Pack104.Surge020.core0
#check Pack104.Surge020.tested0
#print axioms Pack104.Surge020.tested0
#check Pack104.Surge020.core1
#print axioms Pack104.Surge020.core1
#check Pack104.Surge020.tested1
#print axioms Pack104.Surge020.tested1
#check Pack104.Surge020.proved
#print axioms Pack104.Surge020.proved
#check Pack104.Surge020.verified
#print axioms Pack104.Surge020.verified
#check Pack104.Surge021.core0
#print axioms Pack104.Surge021.core0
#check Pack104.Surge021.tested0
#print axioms Pack104.Surge021.tested0
#check Pack104.Surge021.proved
#print axioms Pack104.Surge021.proved
#check Pack104.Surge021.verified
#print axioms Pack104.Surge021.verified
#check Pack104.Surge022.core0
#print axioms Pack104.Surge022.core0
#check Pack104.Surge022.tested0
#print axioms Pack104.Surge022.tested0
#check Pack104.Surge022.core1
#print axioms Pack104.Surge022.core1
#check Pack104.Surge022.tested1
#print axioms Pack104.Surge022.tested1
#check Pack104.Surge022.proved
#print axioms Pack104.Surge022.proved
#check Pack104.Surge022.verified
#print axioms Pack104.Surge022.verified
#check Pack104.Surge023.core0
#print axioms Pack104.Surge023.core0
#check Pack104.Surge023.tested0
#print axioms Pack104.Surge023.tested0
#check Pack104.Surge023.proved
#print axioms Pack104.Surge023.proved
#check Pack104.Surge023.verified
#print axioms Pack104.Surge023.verified
#check Pack104.Surge024.core0
#print axioms Pack104.Surge024.core0
#check Pack104.Surge024.tested0
#print axioms Pack104.Surge024.tested0
#check Pack104.Surge024.proved
#print axioms Pack104.Surge024.proved
#check Pack104.Surge024.verified
#print axioms Pack104.Surge024.verified
#check Pack104.Surge025.core0
#print axioms Pack104.Surge025.core0
#check Pack104.Surge025.tested0
#print axioms Pack104.Surge025.tested0
#check Pack104.Surge025.core1
#print axioms Pack104.Surge025.core1
#check Pack104.Surge025.tested1
#print axioms Pack104.Surge025.tested1
#check Pack104.Surge025.proved
#print axioms Pack104.Surge025.proved
#check Pack104.Surge025.verified
#print axioms Pack104.Surge025.verified
#check Pack104.Surge026.core0
#print axioms Pack104.Surge026.core0
#check Pack104.Surge026.tested0
#print axioms Pack104.Surge026.tested0
#check Pack104.Surge026.proved
#print axioms Pack104.Surge026.proved
#check Pack104.Surge026.verified
#print axioms Pack104.Surge026.verified
#check Filter106.PieceSurge02.verified
#print axioms Filter106.PieceSurge02.verified
#check Pack104.Surge027.core0
#print axioms Pack104.Surge027.core0
#check Pack104.Surge027.tested0
#print axioms Pack104.Surge027.tested0
#check Pack104.Surge027.proved
#print axioms Pack104.Surge027.proved
#check Pack104.Surge027.verified
#print axioms Pack104.Surge027.verified
#check Pack104.Surge028.core0
#print axioms Pack104.Surge028.core0
#check Pack104.Surge028.tested0
#print axioms Pack104.Surge028.tested0
#check Pack104.Surge028.core1
#print axioms Pack104.Surge028.core1
#check Pack104.Surge028.tested1
#print axioms Pack104.Surge028.tested1
#check Pack104.Surge028.proved
#print axioms Pack104.Surge028.proved
#check Pack104.Surge028.verified
#print axioms Pack104.Surge028.verified
#check Pack104.Surge029.core0
#print axioms Pack104.Surge029.core0
#check Pack104.Surge029.tested0
#print axioms Pack104.Surge029.tested0
#check Pack104.Surge029.proved
#print axioms Pack104.Surge029.proved
#check Pack104.Surge029.verified
#print axioms Pack104.Surge029.verified
#check Pack104.Surge030.core0
#print axioms Pack104.Surge030.core0
#check Pack104.Surge030.tested0
#print axioms Pack104.Surge030.tested0
#check Pack104.Surge030.core1
#print axioms Pack104.Surge030.core1
#check Pack104.Surge030.tested1
#print axioms Pack104.Surge030.tested1
#check Pack104.Surge030.proved
#print axioms Pack104.Surge030.proved
#check Pack104.Surge030.verified
#print axioms Pack104.Surge030.verified
#check Pack104.Surge031.core0
#print axioms Pack104.Surge031.core0
#check Pack104.Surge031.tested0
#print axioms Pack104.Surge031.tested0
#check Pack104.Surge031.proved
#print axioms Pack104.Surge031.proved
#check Pack104.Surge031.verified
#print axioms Pack104.Surge031.verified
#check Pack104.Surge032.core0
#print axioms Pack104.Surge032.core0
#check Pack104.Surge032.tested0
#print axioms Pack104.Surge032.tested0
#check Pack104.Surge032.core1
#print axioms Pack104.Surge032.core1
#check Pack104.Surge032.tested1
#print axioms Pack104.Surge032.tested1
#check Pack104.Surge032.proved
#print axioms Pack104.Surge032.proved
#check Pack104.Surge032.verified
#print axioms Pack104.Surge032.verified
#check Pack104.Surge033.core0
#print axioms Pack104.Surge033.core0
#check Pack104.Surge033.tested0
#print axioms Pack104.Surge033.tested0
#check Pack104.Surge033.core1
#print axioms Pack104.Surge033.core1
#check Pack104.Surge033.tested1
#print axioms Pack104.Surge033.tested1
#check Pack104.Surge033.proved
#print axioms Pack104.Surge033.proved
#check Pack104.Surge033.verified
#print axioms Pack104.Surge033.verified
#check Pack104.Surge034.core0
#print axioms Pack104.Surge034.core0
#check Pack104.Surge034.tested0
#print axioms Pack104.Surge034.tested0
#check Pack104.Surge034.proved
#print axioms Pack104.Surge034.proved
#check Pack104.Surge034.verified
#print axioms Pack104.Surge034.verified
#check Pack104.Surge035.core0
#print axioms Pack104.Surge035.core0
#check Pack104.Surge035.tested0
#print axioms Pack104.Surge035.tested0
#check Pack104.Surge035.core1
#print axioms Pack104.Surge035.core1
#check Pack104.Surge035.tested1
#print axioms Pack104.Surge035.tested1
#check Pack104.Surge035.proved
#print axioms Pack104.Surge035.proved
#check Pack104.Surge035.verified
#print axioms Pack104.Surge035.verified
#check Filter106.PieceSurge03.verified
#print axioms Filter106.PieceSurge03.verified
#check Pack104.Surge036.core0
#print axioms Pack104.Surge036.core0
#check Pack104.Surge036.tested0
#print axioms Pack104.Surge036.tested0
#check Pack104.Surge036.proved
#print axioms Pack104.Surge036.proved
#check Pack104.Surge036.verified
#print axioms Pack104.Surge036.verified
#check Pack104.Surge037.core0
#print axioms Pack104.Surge037.core0
#check Pack104.Surge037.tested0
#print axioms Pack104.Surge037.tested0
#check Pack104.Surge037.proved
#print axioms Pack104.Surge037.proved
#check Pack104.Surge037.verified
#print axioms Pack104.Surge037.verified
#check Pack104.Surge038.core0
#print axioms Pack104.Surge038.core0
#check Pack104.Surge038.tested0
#print axioms Pack104.Surge038.tested0
#check Pack104.Surge038.core1
#print axioms Pack104.Surge038.core1
#check Pack104.Surge038.tested1
#print axioms Pack104.Surge038.tested1
#check Pack104.Surge038.core2
#print axioms Pack104.Surge038.core2
#check Pack104.Surge038.tested2
#print axioms Pack104.Surge038.tested2
#check Pack104.Surge038.core3
#print axioms Pack104.Surge038.core3
#check Pack104.Surge038.tested3
#print axioms Pack104.Surge038.tested3
#check Pack104.Surge038.proved
#print axioms Pack104.Surge038.proved
#check Pack104.Surge038.verified
#print axioms Pack104.Surge038.verified
#check Pack104.Surge039.core0
#print axioms Pack104.Surge039.core0
#check Pack104.Surge039.tested0
#print axioms Pack104.Surge039.tested0
#check Pack104.Surge039.core1
#print axioms Pack104.Surge039.core1
#check Pack104.Surge039.tested1
#print axioms Pack104.Surge039.tested1
#check Pack104.Surge039.core2
#print axioms Pack104.Surge039.core2
#check Pack104.Surge039.tested2
#print axioms Pack104.Surge039.tested2
#check Pack104.Surge039.proved
#print axioms Pack104.Surge039.proved
#check Pack104.Surge039.verified
#print axioms Pack104.Surge039.verified
#check Pack104.Surge040.core0
#print axioms Pack104.Surge040.core0
#check Pack104.Surge040.tested0
#print axioms Pack104.Surge040.tested0
#check Pack104.Surge040.core1
#print axioms Pack104.Surge040.core1
#check Pack104.Surge040.tested1
#print axioms Pack104.Surge040.tested1
#check Pack104.Surge040.core2
#print axioms Pack104.Surge040.core2
#check Pack104.Surge040.tested2
#print axioms Pack104.Surge040.tested2
#check Pack104.Surge040.proved
#print axioms Pack104.Surge040.proved
#check Pack104.Surge040.verified
#print axioms Pack104.Surge040.verified
#check Pack104.Surge041.core0
#print axioms Pack104.Surge041.core0
#check Pack104.Surge041.tested0
#print axioms Pack104.Surge041.tested0
#check Pack104.Surge041.core1
#print axioms Pack104.Surge041.core1
#check Pack104.Surge041.tested1
#print axioms Pack104.Surge041.tested1
#check Pack104.Surge041.core2
#print axioms Pack104.Surge041.core2
#check Pack104.Surge041.tested2
#print axioms Pack104.Surge041.tested2
#check Pack104.Surge041.proved
#print axioms Pack104.Surge041.proved
#check Pack104.Surge041.verified
#print axioms Pack104.Surge041.verified
#check Pack104.Surge042.core0
#print axioms Pack104.Surge042.core0
#check Pack104.Surge042.tested0
#print axioms Pack104.Surge042.tested0
#check Pack104.Surge042.core1
#print axioms Pack104.Surge042.core1
#check Pack104.Surge042.tested1
#print axioms Pack104.Surge042.tested1
#check Pack104.Surge042.core2
#print axioms Pack104.Surge042.core2
#check Pack104.Surge042.tested2
#print axioms Pack104.Surge042.tested2
#check Pack104.Surge042.core3
#print axioms Pack104.Surge042.core3
#check Pack104.Surge042.tested3
#print axioms Pack104.Surge042.tested3
#check Pack104.Surge042.proved
#print axioms Pack104.Surge042.proved
#check Pack104.Surge042.verified
#print axioms Pack104.Surge042.verified
#check Pack104.Surge043.core0
#print axioms Pack104.Surge043.core0
#check Pack104.Surge043.tested0
#print axioms Pack104.Surge043.tested0
#check Pack104.Surge043.core1
#print axioms Pack104.Surge043.core1
#check Pack104.Surge043.tested1
#print axioms Pack104.Surge043.tested1
#check Pack104.Surge043.core2
#print axioms Pack104.Surge043.core2
#check Pack104.Surge043.tested2
#print axioms Pack104.Surge043.tested2
#check Pack104.Surge043.proved
#print axioms Pack104.Surge043.proved
#check Pack104.Surge043.verified
#print axioms Pack104.Surge043.verified
#check Pack104.Surge044.core0
#print axioms Pack104.Surge044.core0
#check Pack104.Surge044.tested0
#print axioms Pack104.Surge044.tested0
#check Pack104.Surge044.proved
#print axioms Pack104.Surge044.proved
#check Pack104.Surge044.verified
#print axioms Pack104.Surge044.verified
#check Filter106.PieceSurge04.verified
#print axioms Filter106.PieceSurge04.verified
#check Pack104.Surge045.core0
#print axioms Pack104.Surge045.core0
#check Pack104.Surge045.tested0
#print axioms Pack104.Surge045.tested0
#check Pack104.Surge045.core1
#print axioms Pack104.Surge045.core1
#check Pack104.Surge045.tested1
#print axioms Pack104.Surge045.tested1
#check Pack104.Surge045.core2
#print axioms Pack104.Surge045.core2
#check Pack104.Surge045.tested2
#print axioms Pack104.Surge045.tested2
#check Pack104.Surge045.core3
#print axioms Pack104.Surge045.core3
#check Pack104.Surge045.tested3
#print axioms Pack104.Surge045.tested3
#check Pack104.Surge045.proved
#print axioms Pack104.Surge045.proved
#check Pack104.Surge045.verified
#print axioms Pack104.Surge045.verified
#check Pack104.Surge046.core0
#print axioms Pack104.Surge046.core0
#check Pack104.Surge046.tested0
#print axioms Pack104.Surge046.tested0
#check Pack104.Surge046.core1
#print axioms Pack104.Surge046.core1
#check Pack104.Surge046.tested1
#print axioms Pack104.Surge046.tested1
#check Pack104.Surge046.core2
#print axioms Pack104.Surge046.core2
#check Pack104.Surge046.tested2
#print axioms Pack104.Surge046.tested2
#check Pack104.Surge046.core3
#print axioms Pack104.Surge046.core3
#check Pack104.Surge046.tested3
#print axioms Pack104.Surge046.tested3
#check Pack104.Surge046.proved
#print axioms Pack104.Surge046.proved
#check Pack104.Surge046.verified
#print axioms Pack104.Surge046.verified
#check Pack104.Surge047.core0
#print axioms Pack104.Surge047.core0
#check Pack104.Surge047.tested0
#print axioms Pack104.Surge047.tested0
#check Pack104.Surge047.core1
#print axioms Pack104.Surge047.core1
#check Pack104.Surge047.tested1
#print axioms Pack104.Surge047.tested1
#check Pack104.Surge047.core2
#print axioms Pack104.Surge047.core2
#check Pack104.Surge047.tested2
#print axioms Pack104.Surge047.tested2
#check Pack104.Surge047.proved
#print axioms Pack104.Surge047.proved
#check Pack104.Surge047.verified
#print axioms Pack104.Surge047.verified
#check Pack104.Surge048.core0
#print axioms Pack104.Surge048.core0
#check Pack104.Surge048.tested0
#print axioms Pack104.Surge048.tested0
#check Pack104.Surge048.core1
#print axioms Pack104.Surge048.core1
#check Pack104.Surge048.tested1
#print axioms Pack104.Surge048.tested1
#check Pack104.Surge048.core2
#print axioms Pack104.Surge048.core2
#check Pack104.Surge048.tested2
#print axioms Pack104.Surge048.tested2
#check Pack104.Surge048.core3
#print axioms Pack104.Surge048.core3
#check Pack104.Surge048.tested3
#print axioms Pack104.Surge048.tested3
#check Pack104.Surge048.proved
#print axioms Pack104.Surge048.proved
#check Pack104.Surge048.verified
#print axioms Pack104.Surge048.verified
#check Pack104.Surge049.core0
#print axioms Pack104.Surge049.core0
#check Pack104.Surge049.tested0
#print axioms Pack104.Surge049.tested0
#check Pack104.Surge049.core1
#print axioms Pack104.Surge049.core1
#check Pack104.Surge049.tested1
#print axioms Pack104.Surge049.tested1
#check Pack104.Surge049.core2
#print axioms Pack104.Surge049.core2
#check Pack104.Surge049.tested2
#print axioms Pack104.Surge049.tested2
#check Pack104.Surge049.core3
#print axioms Pack104.Surge049.core3
#check Pack104.Surge049.tested3
#print axioms Pack104.Surge049.tested3
#check Pack104.Surge049.proved
#print axioms Pack104.Surge049.proved
#check Pack104.Surge049.verified
#print axioms Pack104.Surge049.verified
#check Pack104.Surge050.core0
#print axioms Pack104.Surge050.core0
#check Pack104.Surge050.tested0
#print axioms Pack104.Surge050.tested0
#check Pack104.Surge050.proved
#print axioms Pack104.Surge050.proved
#check Pack104.Surge050.verified
#print axioms Pack104.Surge050.verified
#check Pack104.Surge051.core0
#print axioms Pack104.Surge051.core0
#check Pack104.Surge051.tested0
#print axioms Pack104.Surge051.tested0
#check Pack104.Surge051.core1
#print axioms Pack104.Surge051.core1
#check Pack104.Surge051.tested1
#print axioms Pack104.Surge051.tested1
#check Pack104.Surge051.core2
#print axioms Pack104.Surge051.core2
#check Pack104.Surge051.tested2
#print axioms Pack104.Surge051.tested2
#check Pack104.Surge051.core3
#print axioms Pack104.Surge051.core3
#check Pack104.Surge051.tested3
#print axioms Pack104.Surge051.tested3
#check Pack104.Surge051.proved
#print axioms Pack104.Surge051.proved
#check Pack104.Surge051.verified
#print axioms Pack104.Surge051.verified
#check Pack104.Surge052.core0
#print axioms Pack104.Surge052.core0
#check Pack104.Surge052.tested0
#print axioms Pack104.Surge052.tested0
#check Pack104.Surge052.core1
#print axioms Pack104.Surge052.core1
#check Pack104.Surge052.tested1
#print axioms Pack104.Surge052.tested1
#check Pack104.Surge052.core2
#print axioms Pack104.Surge052.core2
#check Pack104.Surge052.tested2
#print axioms Pack104.Surge052.tested2
#check Pack104.Surge052.core3
#print axioms Pack104.Surge052.core3
#check Pack104.Surge052.tested3
#print axioms Pack104.Surge052.tested3
#check Pack104.Surge052.proved
#print axioms Pack104.Surge052.proved
#check Pack104.Surge052.verified
#print axioms Pack104.Surge052.verified
#check Pack104.Surge053.core0
#print axioms Pack104.Surge053.core0
#check Pack104.Surge053.tested0
#print axioms Pack104.Surge053.tested0
#check Pack104.Surge053.core1
#print axioms Pack104.Surge053.core1
#check Pack104.Surge053.tested1
#print axioms Pack104.Surge053.tested1
#check Pack104.Surge053.core2
#print axioms Pack104.Surge053.core2
#check Pack104.Surge053.tested2
#print axioms Pack104.Surge053.tested2
#check Pack104.Surge053.core3
#print axioms Pack104.Surge053.core3
#check Pack104.Surge053.tested3
#print axioms Pack104.Surge053.tested3
#check Pack104.Surge053.proved
#print axioms Pack104.Surge053.proved
#check Pack104.Surge053.verified
#print axioms Pack104.Surge053.verified
#check Filter106.PieceSurge05.verified
#print axioms Filter106.PieceSurge05.verified
#check Pack104.Surge054.core0
#print axioms Pack104.Surge054.core0
#check Pack104.Surge054.tested0
#print axioms Pack104.Surge054.tested0
#check Pack104.Surge054.core1
#print axioms Pack104.Surge054.core1
#check Pack104.Surge054.tested1
#print axioms Pack104.Surge054.tested1
#check Pack104.Surge054.core2
#print axioms Pack104.Surge054.core2
#check Pack104.Surge054.tested2
#print axioms Pack104.Surge054.tested2
#check Pack104.Surge054.proved
#print axioms Pack104.Surge054.proved
#check Pack104.Surge054.verified
#print axioms Pack104.Surge054.verified
#check Pack104.Surge055.core0
#print axioms Pack104.Surge055.core0
#check Pack104.Surge055.tested0
#print axioms Pack104.Surge055.tested0
#check Pack104.Surge055.core1
#print axioms Pack104.Surge055.core1
#check Pack104.Surge055.tested1
#print axioms Pack104.Surge055.tested1
#check Pack104.Surge055.core2
#print axioms Pack104.Surge055.core2
#check Pack104.Surge055.tested2
#print axioms Pack104.Surge055.tested2
#check Pack104.Surge055.proved
#print axioms Pack104.Surge055.proved
#check Pack104.Surge055.verified
#print axioms Pack104.Surge055.verified
#check Pack104.Surge056.core0
#print axioms Pack104.Surge056.core0
#check Pack104.Surge056.tested0
#print axioms Pack104.Surge056.tested0
#check Pack104.Surge056.core1
#print axioms Pack104.Surge056.core1
#check Pack104.Surge056.tested1
#print axioms Pack104.Surge056.tested1
#check Pack104.Surge056.core2
#print axioms Pack104.Surge056.core2
#check Pack104.Surge056.tested2
#print axioms Pack104.Surge056.tested2
#check Pack104.Surge056.proved
#print axioms Pack104.Surge056.proved
#check Pack104.Surge056.verified
#print axioms Pack104.Surge056.verified
#check Pack104.Surge057.core0
#print axioms Pack104.Surge057.core0
#check Pack104.Surge057.tested0
#print axioms Pack104.Surge057.tested0
#check Pack104.Surge057.proved
#print axioms Pack104.Surge057.proved
#check Pack104.Surge057.verified
#print axioms Pack104.Surge057.verified
#check Pack104.Surge058.core0
#print axioms Pack104.Surge058.core0
#check Pack104.Surge058.tested0
#print axioms Pack104.Surge058.tested0
#check Pack104.Surge058.proved
#print axioms Pack104.Surge058.proved
#check Pack104.Surge058.verified
#print axioms Pack104.Surge058.verified
#check Pack104.Surge059.core0
#print axioms Pack104.Surge059.core0
#check Pack104.Surge059.tested0
#print axioms Pack104.Surge059.tested0
#check Pack104.Surge059.core1
#print axioms Pack104.Surge059.core1
#check Pack104.Surge059.tested1
#print axioms Pack104.Surge059.tested1
#check Pack104.Surge059.core2
#print axioms Pack104.Surge059.core2
#check Pack104.Surge059.tested2
#print axioms Pack104.Surge059.tested2
#check Pack104.Surge059.proved
#print axioms Pack104.Surge059.proved
#check Pack104.Surge059.verified
#print axioms Pack104.Surge059.verified
#check Pack104.Surge060.core0
#print axioms Pack104.Surge060.core0
#check Pack104.Surge060.tested0
#print axioms Pack104.Surge060.tested0
#check Pack104.Surge060.core1
#print axioms Pack104.Surge060.core1
#check Pack104.Surge060.tested1
#print axioms Pack104.Surge060.tested1
#check Pack104.Surge060.proved
#print axioms Pack104.Surge060.proved
#check Pack104.Surge060.verified
#print axioms Pack104.Surge060.verified
#check Pack104.Surge061.core0
#print axioms Pack104.Surge061.core0
#check Pack104.Surge061.tested0
#print axioms Pack104.Surge061.tested0
#check Pack104.Surge061.core1
#print axioms Pack104.Surge061.core1
#check Pack104.Surge061.tested1
#print axioms Pack104.Surge061.tested1
#check Pack104.Surge061.core2
#print axioms Pack104.Surge061.core2
#check Pack104.Surge061.tested2
#print axioms Pack104.Surge061.tested2
#check Pack104.Surge061.proved
#print axioms Pack104.Surge061.proved
#check Pack104.Surge061.verified
#print axioms Pack104.Surge061.verified
#check Pack104.Surge062.core0
#print axioms Pack104.Surge062.core0
#check Pack104.Surge062.tested0
#print axioms Pack104.Surge062.tested0
#check Pack104.Surge062.core1
#print axioms Pack104.Surge062.core1
#check Pack104.Surge062.tested1
#print axioms Pack104.Surge062.tested1
#check Pack104.Surge062.core2
#print axioms Pack104.Surge062.core2
#check Pack104.Surge062.tested2
#print axioms Pack104.Surge062.tested2
#check Pack104.Surge062.proved
#print axioms Pack104.Surge062.proved
#check Pack104.Surge062.verified
#print axioms Pack104.Surge062.verified
#check Filter106.PieceSurge06.verified
#print axioms Filter106.PieceSurge06.verified
#check Pack104.Surge063.core0
#print axioms Pack104.Surge063.core0
#check Pack104.Surge063.tested0
#print axioms Pack104.Surge063.tested0
#check Pack104.Surge063.core1
#print axioms Pack104.Surge063.core1
#check Pack104.Surge063.tested1
#print axioms Pack104.Surge063.tested1
#check Pack104.Surge063.core2
#print axioms Pack104.Surge063.core2
#check Pack104.Surge063.tested2
#print axioms Pack104.Surge063.tested2
#check Pack104.Surge063.core3
#print axioms Pack104.Surge063.core3
#check Pack104.Surge063.tested3
#print axioms Pack104.Surge063.tested3
#check Pack104.Surge063.proved
#print axioms Pack104.Surge063.proved
#check Pack104.Surge063.verified
#print axioms Pack104.Surge063.verified
#check Pack104.Surge064.core0
#print axioms Pack104.Surge064.core0
#check Pack104.Surge064.tested0
#print axioms Pack104.Surge064.tested0
#check Pack104.Surge064.core1
#print axioms Pack104.Surge064.core1
#check Pack104.Surge064.tested1
#print axioms Pack104.Surge064.tested1
#check Pack104.Surge064.core2
#print axioms Pack104.Surge064.core2
#check Pack104.Surge064.tested2
#print axioms Pack104.Surge064.tested2
#check Pack104.Surge064.core3
#print axioms Pack104.Surge064.core3
#check Pack104.Surge064.tested3
#print axioms Pack104.Surge064.tested3
#check Pack104.Surge064.proved
#print axioms Pack104.Surge064.proved
#check Pack104.Surge064.verified
#print axioms Pack104.Surge064.verified
#check Pack104.Surge065.core0
#print axioms Pack104.Surge065.core0
#check Pack104.Surge065.tested0
#print axioms Pack104.Surge065.tested0
#check Pack104.Surge065.core1
#print axioms Pack104.Surge065.core1
#check Pack104.Surge065.tested1
#print axioms Pack104.Surge065.tested1
#check Pack104.Surge065.core2
#print axioms Pack104.Surge065.core2
#check Pack104.Surge065.tested2
#print axioms Pack104.Surge065.tested2
#check Pack104.Surge065.proved
#print axioms Pack104.Surge065.proved
#check Pack104.Surge065.verified
#print axioms Pack104.Surge065.verified
#check Pack104.Surge066.core0
#print axioms Pack104.Surge066.core0
#check Pack104.Surge066.tested0
#print axioms Pack104.Surge066.tested0
#check Pack104.Surge066.core1
#print axioms Pack104.Surge066.core1
#check Pack104.Surge066.tested1
#print axioms Pack104.Surge066.tested1
#check Pack104.Surge066.core2
#print axioms Pack104.Surge066.core2
#check Pack104.Surge066.tested2
#print axioms Pack104.Surge066.tested2
#check Pack104.Surge066.core3
#print axioms Pack104.Surge066.core3
#check Pack104.Surge066.tested3
#print axioms Pack104.Surge066.tested3
#check Pack104.Surge066.proved
#print axioms Pack104.Surge066.proved
#check Pack104.Surge066.verified
#print axioms Pack104.Surge066.verified
#check Pack104.Surge067.core0
#print axioms Pack104.Surge067.core0
#check Pack104.Surge067.tested0
#print axioms Pack104.Surge067.tested0
#check Pack104.Surge067.core1
#print axioms Pack104.Surge067.core1
#check Pack104.Surge067.tested1
#print axioms Pack104.Surge067.tested1
#check Pack104.Surge067.proved
#print axioms Pack104.Surge067.proved
#check Pack104.Surge067.verified
#print axioms Pack104.Surge067.verified
#check Pack104.Surge068.core0
#print axioms Pack104.Surge068.core0
#check Pack104.Surge068.tested0
#print axioms Pack104.Surge068.tested0
#check Pack104.Surge068.proved
#print axioms Pack104.Surge068.proved
#check Pack104.Surge068.verified
#print axioms Pack104.Surge068.verified
#check Pack104.Surge069.core0
#print axioms Pack104.Surge069.core0
#check Pack104.Surge069.tested0
#print axioms Pack104.Surge069.tested0
#check Pack104.Surge069.proved
#print axioms Pack104.Surge069.proved
#check Pack104.Surge069.verified
#print axioms Pack104.Surge069.verified
#check Pack104.Surge070.core0
#print axioms Pack104.Surge070.core0
#check Pack104.Surge070.tested0
#print axioms Pack104.Surge070.tested0
#check Pack104.Surge070.proved
#print axioms Pack104.Surge070.proved
#check Pack104.Surge070.verified
#print axioms Pack104.Surge070.verified
#check Pack104.Surge071.core0
#print axioms Pack104.Surge071.core0
#check Pack104.Surge071.tested0
#print axioms Pack104.Surge071.tested0
#check Pack104.Surge071.core1
#print axioms Pack104.Surge071.core1
#check Pack104.Surge071.tested1
#print axioms Pack104.Surge071.tested1
#check Pack104.Surge071.core2
#print axioms Pack104.Surge071.core2
#check Pack104.Surge071.tested2
#print axioms Pack104.Surge071.tested2
#check Pack104.Surge071.proved
#print axioms Pack104.Surge071.proved
#check Pack104.Surge071.verified
#print axioms Pack104.Surge071.verified
#check Filter106.PieceSurge07.verified
#print axioms Filter106.PieceSurge07.verified
#check Pack104.Surge072.core0
#print axioms Pack104.Surge072.core0
#check Pack104.Surge072.tested0
#print axioms Pack104.Surge072.tested0
#check Pack104.Surge072.core1
#print axioms Pack104.Surge072.core1
#check Pack104.Surge072.tested1
#print axioms Pack104.Surge072.tested1
#check Pack104.Surge072.core2
#print axioms Pack104.Surge072.core2
#check Pack104.Surge072.tested2
#print axioms Pack104.Surge072.tested2
#check Pack104.Surge072.proved
#print axioms Pack104.Surge072.proved
#check Pack104.Surge072.verified
#print axioms Pack104.Surge072.verified
#check Pack104.Surge073.core0
#print axioms Pack104.Surge073.core0
#check Pack104.Surge073.tested0
#print axioms Pack104.Surge073.tested0
#check Pack104.Surge073.core1
#print axioms Pack104.Surge073.core1
#check Pack104.Surge073.tested1
#print axioms Pack104.Surge073.tested1
#check Pack104.Surge073.core2
#print axioms Pack104.Surge073.core2
#check Pack104.Surge073.tested2
#print axioms Pack104.Surge073.tested2
#check Pack104.Surge073.proved
#print axioms Pack104.Surge073.proved
#check Pack104.Surge073.verified
#print axioms Pack104.Surge073.verified
#check Pack104.Surge074.core0
#print axioms Pack104.Surge074.core0
#check Pack104.Surge074.tested0
#print axioms Pack104.Surge074.tested0
#check Pack104.Surge074.core1
#print axioms Pack104.Surge074.core1
#check Pack104.Surge074.tested1
#print axioms Pack104.Surge074.tested1
#check Pack104.Surge074.core2
#print axioms Pack104.Surge074.core2
#check Pack104.Surge074.tested2
#print axioms Pack104.Surge074.tested2
#check Pack104.Surge074.proved
#print axioms Pack104.Surge074.proved
#check Pack104.Surge074.verified
#print axioms Pack104.Surge074.verified
#check Pack104.Surge075.core0
#print axioms Pack104.Surge075.core0
#check Pack104.Surge075.tested0
#print axioms Pack104.Surge075.tested0
#check Pack104.Surge075.core1
#print axioms Pack104.Surge075.core1
#check Pack104.Surge075.tested1
#print axioms Pack104.Surge075.tested1
#check Pack104.Surge075.proved
#print axioms Pack104.Surge075.proved
#check Pack104.Surge075.verified
#print axioms Pack104.Surge075.verified
#check Pack104.Surge076.core0
#print axioms Pack104.Surge076.core0
#check Pack104.Surge076.tested0
#print axioms Pack104.Surge076.tested0
#check Pack104.Surge076.proved
#print axioms Pack104.Surge076.proved
#check Pack104.Surge076.verified
#print axioms Pack104.Surge076.verified
#check Pack104.Surge077.core0
#print axioms Pack104.Surge077.core0
#check Pack104.Surge077.tested0
#print axioms Pack104.Surge077.tested0
#check Pack104.Surge077.core1
#print axioms Pack104.Surge077.core1
#check Pack104.Surge077.tested1
#print axioms Pack104.Surge077.tested1
#check Pack104.Surge077.core2
#print axioms Pack104.Surge077.core2
#check Pack104.Surge077.tested2
#print axioms Pack104.Surge077.tested2
#check Pack104.Surge077.proved
#print axioms Pack104.Surge077.proved
#check Pack104.Surge077.verified
#print axioms Pack104.Surge077.verified
#check Pack104.Surge078.core0
#print axioms Pack104.Surge078.core0
#check Pack104.Surge078.tested0
#print axioms Pack104.Surge078.tested0
#check Pack104.Surge078.core1
#print axioms Pack104.Surge078.core1
#check Pack104.Surge078.tested1
#print axioms Pack104.Surge078.tested1
#check Pack104.Surge078.core2
#print axioms Pack104.Surge078.core2
#check Pack104.Surge078.tested2
#print axioms Pack104.Surge078.tested2
#check Pack104.Surge078.proved
#print axioms Pack104.Surge078.proved
#check Pack104.Surge078.verified
#print axioms Pack104.Surge078.verified
#check Pack104.Surge079.core0
#print axioms Pack104.Surge079.core0
#check Pack104.Surge079.tested0
#print axioms Pack104.Surge079.tested0
#check Pack104.Surge079.proved
#print axioms Pack104.Surge079.proved
#check Pack104.Surge079.verified
#print axioms Pack104.Surge079.verified
#check Pack104.Surge080.core0
#print axioms Pack104.Surge080.core0
#check Pack104.Surge080.tested0
#print axioms Pack104.Surge080.tested0
#check Pack104.Surge080.proved
#print axioms Pack104.Surge080.proved
#check Pack104.Surge080.verified
#print axioms Pack104.Surge080.verified
#check Filter106.PieceSurge08.verified
#print axioms Filter106.PieceSurge08.verified
#check Pack104.Surge081.core0
#print axioms Pack104.Surge081.core0
#check Pack104.Surge081.tested0
#print axioms Pack104.Surge081.tested0
#check Pack104.Surge081.core1
#print axioms Pack104.Surge081.core1
#check Pack104.Surge081.tested1
#print axioms Pack104.Surge081.tested1
#check Pack104.Surge081.core2
#print axioms Pack104.Surge081.core2
#check Pack104.Surge081.tested2
#print axioms Pack104.Surge081.tested2
#check Pack104.Surge081.proved
#print axioms Pack104.Surge081.proved
#check Pack104.Surge081.verified
#print axioms Pack104.Surge081.verified
#check Pack104.Surge082.core0
#print axioms Pack104.Surge082.core0
#check Pack104.Surge082.tested0
#print axioms Pack104.Surge082.tested0
#check Pack104.Surge082.proved
#print axioms Pack104.Surge082.proved
#check Pack104.Surge082.verified
#print axioms Pack104.Surge082.verified
#check Pack104.Surge083.core0
#print axioms Pack104.Surge083.core0
#check Pack104.Surge083.tested0
#print axioms Pack104.Surge083.tested0
#check Pack104.Surge083.proved
#print axioms Pack104.Surge083.proved
#check Pack104.Surge083.verified
#print axioms Pack104.Surge083.verified
#check Pack104.Surge084.core0
#print axioms Pack104.Surge084.core0
#check Pack104.Surge084.tested0
#print axioms Pack104.Surge084.tested0
#check Pack104.Surge084.core1
#print axioms Pack104.Surge084.core1
#check Pack104.Surge084.tested1
#print axioms Pack104.Surge084.tested1
#check Pack104.Surge084.proved
#print axioms Pack104.Surge084.proved
#check Pack104.Surge084.verified
#print axioms Pack104.Surge084.verified
#check Pack104.Surge085.core0
#print axioms Pack104.Surge085.core0
#check Pack104.Surge085.tested0
#print axioms Pack104.Surge085.tested0
#check Pack104.Surge085.core1
#print axioms Pack104.Surge085.core1
#check Pack104.Surge085.tested1
#print axioms Pack104.Surge085.tested1
#check Pack104.Surge085.proved
#print axioms Pack104.Surge085.proved
#check Pack104.Surge085.verified
#print axioms Pack104.Surge085.verified
#check Pack104.Surge086.core0
#print axioms Pack104.Surge086.core0
#check Pack104.Surge086.tested0
#print axioms Pack104.Surge086.tested0
#check Pack104.Surge086.core1
#print axioms Pack104.Surge086.core1
#check Pack104.Surge086.tested1
#print axioms Pack104.Surge086.tested1
#check Pack104.Surge086.proved
#print axioms Pack104.Surge086.proved
#check Pack104.Surge086.verified
#print axioms Pack104.Surge086.verified
#check Pack104.Surge087.core0
#print axioms Pack104.Surge087.core0
#check Pack104.Surge087.tested0
#print axioms Pack104.Surge087.tested0
#check Pack104.Surge087.core1
#print axioms Pack104.Surge087.core1
#check Pack104.Surge087.tested1
#print axioms Pack104.Surge087.tested1
#check Pack104.Surge087.proved
#print axioms Pack104.Surge087.proved
#check Pack104.Surge087.verified
#print axioms Pack104.Surge087.verified
#check Pack104.Surge088.core0
#print axioms Pack104.Surge088.core0
#check Pack104.Surge088.tested0
#print axioms Pack104.Surge088.tested0
#check Pack104.Surge088.core1
#print axioms Pack104.Surge088.core1
#check Pack104.Surge088.tested1
#print axioms Pack104.Surge088.tested1
#check Pack104.Surge088.proved
#print axioms Pack104.Surge088.proved
#check Pack104.Surge088.verified
#print axioms Pack104.Surge088.verified
#check Pack104.Surge089.core0
#print axioms Pack104.Surge089.core0
#check Pack104.Surge089.tested0
#print axioms Pack104.Surge089.tested0
#check Pack104.Surge089.proved
#print axioms Pack104.Surge089.proved
#check Pack104.Surge089.verified
#print axioms Pack104.Surge089.verified
#check Filter106.PieceSurge09.verified
#print axioms Filter106.PieceSurge09.verified
#check Pack104.Surge090.core0
#print axioms Pack104.Surge090.core0
#check Pack104.Surge090.tested0
#print axioms Pack104.Surge090.tested0
#check Pack104.Surge090.proved
#print axioms Pack104.Surge090.proved
#check Pack104.Surge090.verified
#print axioms Pack104.Surge090.verified
#check Pack104.Surge091.core0
#print axioms Pack104.Surge091.core0
#check Pack104.Surge091.tested0
#print axioms Pack104.Surge091.tested0
#check Pack104.Surge091.proved
#print axioms Pack104.Surge091.proved
#check Pack104.Surge091.verified
#print axioms Pack104.Surge091.verified
#check Pack104.Surge092.core0
#print axioms Pack104.Surge092.core0
#check Pack104.Surge092.tested0
#print axioms Pack104.Surge092.tested0
#check Pack104.Surge092.proved
#print axioms Pack104.Surge092.proved
#check Pack104.Surge092.verified
#print axioms Pack104.Surge092.verified
#check Pack104.Surge093.core0
#print axioms Pack104.Surge093.core0
#check Pack104.Surge093.tested0
#print axioms Pack104.Surge093.tested0
#check Pack104.Surge093.proved
#print axioms Pack104.Surge093.proved
#check Pack104.Surge093.verified
#print axioms Pack104.Surge093.verified
#check Pack104.Surge094.core0
#print axioms Pack104.Surge094.core0
#check Pack104.Surge094.tested0
#print axioms Pack104.Surge094.tested0
#check Pack104.Surge094.proved
#print axioms Pack104.Surge094.proved
#check Pack104.Surge094.verified
#print axioms Pack104.Surge094.verified
#check Pack104.Surge095.core0
#print axioms Pack104.Surge095.core0
#check Pack104.Surge095.tested0
#print axioms Pack104.Surge095.tested0
#check Pack104.Surge095.core1
#print axioms Pack104.Surge095.core1
#check Pack104.Surge095.tested1
#print axioms Pack104.Surge095.tested1
#check Pack104.Surge095.proved
#print axioms Pack104.Surge095.proved
#check Pack104.Surge095.verified
#print axioms Pack104.Surge095.verified
#check Pack104.Surge096.core0
#print axioms Pack104.Surge096.core0
#check Pack104.Surge096.tested0
#print axioms Pack104.Surge096.tested0
#check Pack104.Surge096.core1
#print axioms Pack104.Surge096.core1
#check Pack104.Surge096.tested1
#print axioms Pack104.Surge096.tested1
#check Pack104.Surge096.core2
#print axioms Pack104.Surge096.core2
#check Pack104.Surge096.tested2
#print axioms Pack104.Surge096.tested2
#check Pack104.Surge096.proved
#print axioms Pack104.Surge096.proved
#check Pack104.Surge096.verified
#print axioms Pack104.Surge096.verified
#check Pack104.Surge097.core0
#print axioms Pack104.Surge097.core0
#check Pack104.Surge097.tested0
#print axioms Pack104.Surge097.tested0
#check Pack104.Surge097.core1
#print axioms Pack104.Surge097.core1
#check Pack104.Surge097.tested1
#print axioms Pack104.Surge097.tested1
#check Pack104.Surge097.proved
#print axioms Pack104.Surge097.proved
#check Pack104.Surge097.verified
#print axioms Pack104.Surge097.verified
#check Pack104.Surge098.core0
#print axioms Pack104.Surge098.core0
#check Pack104.Surge098.tested0
#print axioms Pack104.Surge098.tested0
#check Pack104.Surge098.core1
#print axioms Pack104.Surge098.core1
#check Pack104.Surge098.tested1
#print axioms Pack104.Surge098.tested1
#check Pack104.Surge098.proved
#print axioms Pack104.Surge098.proved
#check Pack104.Surge098.verified
#print axioms Pack104.Surge098.verified
#check Filter106.PieceSurge10.verified
#print axioms Filter106.PieceSurge10.verified
#check Pack104.Surge099.core0
#print axioms Pack104.Surge099.core0
#check Pack104.Surge099.tested0
#print axioms Pack104.Surge099.tested0
#check Pack104.Surge099.core1
#print axioms Pack104.Surge099.core1
#check Pack104.Surge099.tested1
#print axioms Pack104.Surge099.tested1
#check Pack104.Surge099.core2
#print axioms Pack104.Surge099.core2
#check Pack104.Surge099.tested2
#print axioms Pack104.Surge099.tested2
#check Pack104.Surge099.proved
#print axioms Pack104.Surge099.proved
#check Pack104.Surge099.verified
#print axioms Pack104.Surge099.verified
#check Filter106.PieceSurge11.verified
#print axioms Filter106.PieceSurge11.verified
#check Filter106.BookSurge.verified
#print axioms Filter106.BookSurge.verified
#check Filter106.NewEight.verified
#print axioms Filter106.NewEight.verified
#check Filter106.CombinedRows.verified
#print axioms Filter106.CombinedRows.verified
#check Filter106.CombinedRows.size
#print axioms Filter106.CombinedRows.size
#check Filter106.CombinedRows.distinct
#print axioms Filter106.CombinedRows.distinct
#check Filter106.StillEight.exact0
#print axioms Filter106.StillEight.exact0
#check Filter106.StillEight.exact1
#print axioms Filter106.StillEight.exact1
#check Filter106.StillEight.exact2
#print axioms Filter106.StillEight.exact2
#check Filter106.StillEight.exact3
#print axioms Filter106.StillEight.exact3
#check Filter106.StillEight.exact4
#print axioms Filter106.StillEight.exact4
#check Filter106.StillEight.exact5
#print axioms Filter106.StillEight.exact5
#check Filter106.StillEight.exact6
#print axioms Filter106.StillEight.exact6
#check Filter106.StillEight.exact7
#print axioms Filter106.StillEight.exact7
#check Filter106.StillEight.exact8
#print axioms Filter106.StillEight.exact8
#check Filter106.StillEight.exact9
#print axioms Filter106.StillEight.exact9
#check Filter106.StillEight.exact10
#print axioms Filter106.StillEight.exact10
#check Filter106.StillEight.exact11
#print axioms Filter106.StillEight.exact11
#check Filter106.StillEight.exact12
#print axioms Filter106.StillEight.exact12
#check Filter106.StillEight.exact13
#print axioms Filter106.StillEight.exact13
#check Filter106.StillEight.verified
#print axioms Filter106.StillEight.verified
#check Filter106.progress
#print axioms Filter106.progress
#check Filter106.accounting8
#print axioms Filter106.accounting8
#check Filter106.accounting
#print axioms Filter106.accounting
#check Filter106.split8
#print axioms Filter106.split8
#check Filter106.asked
#print axioms Filter106.asked
#check Filter106.partition
#print axioms Filter106.partition
#check Filter106.archive
#print axioms Filter106.archive
#check Filter106.domain
#print axioms Filter106.domain
#check Filter106.distinct
#print axioms Filter106.distinct
#check Filter106.absent
#print axioms Filter106.absent
#check Filter106.exactGap
#print axioms Filter106.exactGap
#check Filter106.available
#print axioms Filter106.available
#check Filter106.leafIff
#print axioms Filter106.leafIff
#check Filter106.walkIff
#print axioms Filter106.walkIff
#check Filter106.acceptsIff
#print axioms Filter106.acceptsIff
#check Filter106.singleIff
#print axioms Filter106.singleIff
#check Filter106.rowsIff
#print axioms Filter106.rowsIff
#check Filter106.diskIff
#print axioms Filter106.diskIff
#check Filter106.catalogIff
#print axioms Filter106.catalogIff
#check Filter106.trimSupply
#print axioms Filter106.trimSupply
#check Filter106.justKeys
#print axioms Filter106.justKeys
#check Filter106.oneTicket
#print axioms Filter106.oneTicket
#check Filter106.oneCatalog
#print axioms Filter106.oneCatalog
#check Filter106.perDisk
#print axioms Filter106.perDisk
#check Filter106.restrictBlocks
#print axioms Filter106.restrictBlocks
#check Filter106.visited
#print axioms Filter106.visited
#check Filter106.trimBank
#print axioms Filter106.trimBank
#check Filter106.surviving
#print axioms Filter106.surviving
#check Filter106.survivesDisk
#print axioms Filter106.survivesDisk
#check Filter106.localResult
#print axioms Filter106.localResult
#check Filter106.pendingIff
#print axioms Filter106.pendingIff
#check Filter106.passPending
#print axioms Filter106.passPending
#check Filter106.pendingOfBlocks
#print axioms Filter106.pendingOfBlocks
#check Filter106.MostUsed.exact0
#print axioms Filter106.MostUsed.exact0
#check Filter106.MostUsed.verified
#print axioms Filter106.MostUsed.verified
#check Filter106.Regions.member
#print axioms Filter106.Regions.member
#check Filter106.Regions.atMostOne
#print axioms Filter106.Regions.atMostOne
#check Filter106.Regions.unionEq
#print axioms Filter106.Regions.unionEq
#check Filter106.Regions.separated
#print axioms Filter106.Regions.separated
#check Filter106.Regions.labels
#print axioms Filter106.Regions.labels
#check Filter106.Regions.size
#print axioms Filter106.Regions.size
#check Filter106.Regions.partition
#print axioms Filter106.Regions.partition
#check Filter106.Regions.oldCount
#print axioms Filter106.Regions.oldCount
#check Filter106.Regions.newCount
#print axioms Filter106.Regions.newCount
#check Filter106.Regions.newlyCovered
#print axioms Filter106.Regions.newlyCovered
#check Filter106.Regions.key84
#print axioms Filter106.Regions.key84
#check Filter106.Regions.split
#print axioms Filter106.Regions.split
#check Filter106.Matched000.uses
#print axioms Filter106.Matched000.uses
#check Filter106.Matched000.matched
#print axioms Filter106.Matched000.matched
#check Filter106.Matched000.verified
#print axioms Filter106.Matched000.verified
#check Filter106.Matched001.uses
#print axioms Filter106.Matched001.uses
#check Filter106.Matched001.matched
#print axioms Filter106.Matched001.matched
#check Filter106.Matched001.verified
#print axioms Filter106.Matched001.verified
#check Filter106.Matched002.uses
#print axioms Filter106.Matched002.uses
#check Filter106.Matched002.matched
#print axioms Filter106.Matched002.matched
#check Filter106.Matched002.verified
#print axioms Filter106.Matched002.verified
#check Filter106.Matched003.uses
#print axioms Filter106.Matched003.uses
#check Filter106.Matched003.matched
#print axioms Filter106.Matched003.matched
#check Filter106.Matched003.verified
#print axioms Filter106.Matched003.verified
#check Filter106.Matched004.uses
#print axioms Filter106.Matched004.uses
#check Filter106.Matched004.matched
#print axioms Filter106.Matched004.matched
#check Filter106.Matched004.verified
#print axioms Filter106.Matched004.verified
#check Filter106.Matched005.uses
#print axioms Filter106.Matched005.uses
#check Filter106.Matched005.matched
#print axioms Filter106.Matched005.matched
#check Filter106.Matched005.verified
#print axioms Filter106.Matched005.verified
#check Filter106.Matched006.uses
#print axioms Filter106.Matched006.uses
#check Filter106.Matched006.matched
#print axioms Filter106.Matched006.matched
#check Filter106.Matched006.verified
#print axioms Filter106.Matched006.verified
#check Filter106.Matched007.uses
#print axioms Filter106.Matched007.uses
#check Filter106.Matched007.matched
#print axioms Filter106.Matched007.matched
#check Filter106.Matched007.verified
#print axioms Filter106.Matched007.verified
#check Filter106.Matched008.uses
#print axioms Filter106.Matched008.uses
#check Filter106.Matched008.matched
#print axioms Filter106.Matched008.matched
#check Filter106.Matched008.verified
#print axioms Filter106.Matched008.verified
#check Filter106.Matched009.uses
#print axioms Filter106.Matched009.uses
#check Filter106.Matched009.matched
#print axioms Filter106.Matched009.matched
#check Filter106.Matched009.verified
#print axioms Filter106.Matched009.verified
#check Filter106.Matched010.uses
#print axioms Filter106.Matched010.uses
#check Filter106.Matched010.matched
#print axioms Filter106.Matched010.matched
#check Filter106.Matched010.verified
#print axioms Filter106.Matched010.verified
#check Filter106.Matched011.uses
#print axioms Filter106.Matched011.uses
#check Filter106.Matched011.matched
#print axioms Filter106.Matched011.matched
#check Filter106.Matched011.verified
#print axioms Filter106.Matched011.verified
#check Filter106.Matched012.uses
#print axioms Filter106.Matched012.uses
#check Filter106.Matched012.matched
#print axioms Filter106.Matched012.matched
#check Filter106.Matched012.verified
#print axioms Filter106.Matched012.verified
#check Filter106.Matched013.uses
#print axioms Filter106.Matched013.uses
#check Filter106.Matched013.matched
#print axioms Filter106.Matched013.matched
#check Filter106.Matched013.verified
#print axioms Filter106.Matched013.verified
#check Filter106.proved
#print axioms Filter106.proved
#check Filter106.pairKeys
#print axioms Filter106.pairKeys
#check Filter106.total
#print axioms Filter106.total
#check Filter106.different
#print axioms Filter106.different
#check Filter106.verified
#print axioms Filter106.verified
#check Filter106.checkRemaining
#print axioms Filter106.checkRemaining
#check Filter106.ready8
#print axioms Filter106.ready8
#check Filter106.installed8
#print axioms Filter106.installed8
#check Filter106.exactRequired
#print axioms Filter106.exactRequired
#check Filter106.exactBank
#print axioms Filter106.exactBank
#check Filter106.missing
#print axioms Filter106.missing
#check Filter106.newMember
#print axioms Filter106.newMember
#check Filter106.commonKeys
#print axioms Filter106.commonKeys
#check Filter106.matchOne
#print axioms Filter106.matchOne
#check Filter106.ruleOne
#print axioms Filter106.ruleOne
#check Filter106.commonCase
#print axioms Filter106.commonCase
#check Filter106.matchDisk
#print axioms Filter106.matchDisk
#check Filter106.localDisk
#print axioms Filter106.localDisk
#check Filter106.byTrace
#print axioms Filter106.byTrace
#check Filter106.eight
#print axioms Filter106.eight
#check Filter106.minimum
#print axioms Filter106.minimum
#check Filter106.byGroup
#print axioms Filter106.byGroup
#check Filter106.original
#print axioms Filter106.original
#check Filter106.pointwise
#print axioms Filter106.pointwise
#check Filter106.sameTable
#print axioms Filter106.sameTable
