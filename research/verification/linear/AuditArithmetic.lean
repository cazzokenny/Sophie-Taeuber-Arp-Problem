import FilteredSearch
import IntervalExamples
import ExtraLedger
import ExtraIntervals
import NodeFloor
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
    if #[`LinearForms,`TableBounds,`ReadCoordinates,`MixedCuts,`Certificates,`GridProjection,`IntervalSound,`CycleRename,`Branches,`Relabel,`DivideSearch,`RimReduction,`SevenCover,`K7D036,`K7D037Root,`K7D037P0C0,`K7D037P0C2,`K7D037P0C3,`K7D037P0C4,`K7D037P0,`K7D037P1C0,`K7D037P1C1,`K7D037P1C2,`K7D037P1C3,`K7D037P1C4,`K7D037P1C7,`K7D037P1C8,`K7D037P1,`K7D037P2,`K7D037P3C0,`K7D037P3C2,`K7D037P3C3,`K7D037P3,`K7D037P4,`K7D037P5,`K7D037P6,`K7D037,`K7D038Root,`K7D038P0,`K7D038P1,`K7D038P2,`K7D038P3C0,`K7D038P3C5,`K7D038P3C9,`K7D038P3C10,`K7D038P3C11,`K7D038P3C12,`K7D038P3C13,`K7D038P3C14,`K7D038P3C15,`K7D038P3C16,`K7D038P3C19,`K7D038P3,`K7D038P4C0,`K7D038P4C1,`K7D038P4C2,`K7D038P4C3,`K7D038P4C4,`K7D038P4,`K7D038P5,`K7D038P6C0,`K7D038P6C1,`K7D038P6C2,`K7D038P6C3,`K7D038P6C5,`K7D038P6C8,`K7D038P6,`K7D038,`K7D039,`K7D040,`FourRim,`SpokeBalance,`JunctionBounds,`QuadWords,`K9D517,`QuadParity,`NineJunctions,`SpanSearch,`SpanProof,`Excess,`CoreFour,`K7D700Root,`K7D701Root,`K7D702Root,`Via7,`K8D700Root,`K8D701Root,`K8D702Root,`K8D703Root,`Via8,`K7D700P0,`K7D700P1,`K7D700P2,`K7D700,`K7D701P0,`K7D701P1,`K7D701P2,`K7D701P3,`K7D701P4,`K7D701P5,`K7D701P6,`K7D701P7,`K7D701P8,`K7D701,`K7D702P0,`K7D702P1,`K7D702P2,`K7D702P3,`K7D702P4,`K7D702P5,`K7D702P6,`K7D702P7,`K7D702P8,`K7D702,`K8D700P0,`K8D700P1,`K8D700P2,`K8D700,`K8D701P0,`K8D701P1,`K8D701P2,`K8D701,`K8D702P0,`K8D702P1,`K8D702P2,`K8D702,`K8D703P0,`K8D703P1,`K8D703P2,`K8D703P3,`K8D703P4,`K8D703P5,`K8D703P6,`K8D703P7,`K8D703P8,`K8D703,`SmallJunctions,`Filters,`ContactCheck,`Terminals00,`Terminals01,`Terminals02,`Terminals03,`Terminals04,`Terminals05,`Terminals06,`Terminals07,`RecordLedger,`FilteredSearch,`IntervalExamples,`ExtraLedger,`ExtraIntervals,`K8D037,`K8D041,`K8D043,`K8D045,`K8D046,`K8D047,`K8D048,`K8D049,`K8D051,`K8D053,`K8D054,`K8D055,`K8D057,`K8D058,`K8D059,`K8D329,`K8D333,`K8D335,`K8D337,`K8D338,`K8D339,`K8D340,`K8D341,`K8D342,`K8D343,`TreeBase,`TreeCover00,`TreeCover01,`TreeCover02,`TreeCover03,`TreeCover04,`TreeCover05,`TreeCover06,`TreeCover07,`TreeCover08,`TreeCover09,`TreeCover10,`TreeCover11,`TreeCover12,`TreeCover13,`TreeCover14,`TreeCover15,`TreeCover16,`TreeCover17,`TreeCover18,`TreeCover19,`TreeCover20,`TreeCover21,`TreeCover,`TreeClear,`TreeProof,`K7D004,`K7D005,`K7D006,`K7D007,`K7D008,`K7D009,`SevenEdge,`SevenPair,`K7D010,`K7D048,`K7D049,`K7D050,`K7D051,`K7D052,`LeafBase,`LeafCover00,`LeafCover01,`LeafCover02,`LeafCover03,`LeafCover04,`LeafCover05,`LeafCover06,`LeafCover,`LeafClear,`LeafProof,`NodeFloor].contains name then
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
  unless modules == 229 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => #[`LinearForms,`TableBounds,`ReadCoordinates,`MixedCuts,`Certificates,`GridProjection,`IntervalSound,`CycleRename,`Branches,`Relabel,`DivideSearch,`RimReduction,`SevenCover,`K7D036,`K7D037Root,`K7D037P0C0,`K7D037P0C2,`K7D037P0C3,`K7D037P0C4,`K7D037P0,`K7D037P1C0,`K7D037P1C1,`K7D037P1C2,`K7D037P1C3,`K7D037P1C4,`K7D037P1C7,`K7D037P1C8,`K7D037P1,`K7D037P2,`K7D037P3C0,`K7D037P3C2,`K7D037P3C3,`K7D037P3,`K7D037P4,`K7D037P5,`K7D037P6,`K7D037,`K7D038Root,`K7D038P0,`K7D038P1,`K7D038P2,`K7D038P3C0,`K7D038P3C5,`K7D038P3C9,`K7D038P3C10,`K7D038P3C11,`K7D038P3C12,`K7D038P3C13,`K7D038P3C14,`K7D038P3C15,`K7D038P3C16,`K7D038P3C19,`K7D038P3,`K7D038P4C0,`K7D038P4C1,`K7D038P4C2,`K7D038P4C3,`K7D038P4C4,`K7D038P4,`K7D038P5,`K7D038P6C0,`K7D038P6C1,`K7D038P6C2,`K7D038P6C3,`K7D038P6C5,`K7D038P6C8,`K7D038P6,`K7D038,`K7D039,`K7D040,`FourRim,`SpokeBalance,`JunctionBounds,`QuadWords,`K9D517,`QuadParity,`NineJunctions,`SpanSearch,`SpanProof,`Excess,`CoreFour,`K7D700Root,`K7D701Root,`K7D702Root,`Via7,`K8D700Root,`K8D701Root,`K8D702Root,`K8D703Root,`Via8,`K7D700P0,`K7D700P1,`K7D700P2,`K7D700,`K7D701P0,`K7D701P1,`K7D701P2,`K7D701P3,`K7D701P4,`K7D701P5,`K7D701P6,`K7D701P7,`K7D701P8,`K7D701,`K7D702P0,`K7D702P1,`K7D702P2,`K7D702P3,`K7D702P4,`K7D702P5,`K7D702P6,`K7D702P7,`K7D702P8,`K7D702,`K8D700P0,`K8D700P1,`K8D700P2,`K8D700,`K8D701P0,`K8D701P1,`K8D701P2,`K8D701,`K8D702P0,`K8D702P1,`K8D702P2,`K8D702,`K8D703P0,`K8D703P1,`K8D703P2,`K8D703P3,`K8D703P4,`K8D703P5,`K8D703P6,`K8D703P7,`K8D703P8,`K8D703,`SmallJunctions,`Filters,`ContactCheck,`Terminals00,`Terminals01,`Terminals02,`Terminals03,`Terminals04,`Terminals05,`Terminals06,`Terminals07,`RecordLedger,`FilteredSearch,`IntervalExamples,`ExtraLedger,`ExtraIntervals,`K8D037,`K8D041,`K8D043,`K8D045,`K8D046,`K8D047,`K8D048,`K8D049,`K8D051,`K8D053,`K8D054,`K8D055,`K8D057,`K8D058,`K8D059,`K8D329,`K8D333,`K8D335,`K8D337,`K8D338,`K8D339,`K8D340,`K8D341,`K8D342,`K8D343,`TreeBase,`TreeCover00,`TreeCover01,`TreeCover02,`TreeCover03,`TreeCover04,`TreeCover05,`TreeCover06,`TreeCover07,`TreeCover08,`TreeCover09,`TreeCover10,`TreeCover11,`TreeCover12,`TreeCover13,`TreeCover14,`TreeCover15,`TreeCover16,`TreeCover17,`TreeCover18,`TreeCover19,`TreeCover20,`TreeCover21,`TreeCover,`TreeClear,`TreeProof,`K7D004,`K7D005,`K7D006,`K7D007,`K7D008,`K7D009,`SevenEdge,`SevenPair,`K7D010,`K7D048,`K7D049,`K7D050,`K7D051,`K7D052,`LeafBase,`LeafCover00,`LeafCover01,`LeafCover02,`LeafCover03,`LeafCover04,`LeafCover05,`LeafCover06,`LeafCover,`LeafClear,`LeafProof,`NodeFloor].contains (env.header.moduleNames[i.toNat]!)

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
#eval followsBody `Linear78.reject [`Linear78.safeSum,`Linear78.safe,`Linear78.impossible,`Linear78.interior,`Linear78.tangentValid,`Linear78.spanValid,`Linear78.segmentValid,`Linear78.arcValid]
#eval followsBody `Window80.valid [`Linear78.reject,`Window80.gap,`Window80.index,`Window80.reduced,`Window80.impossible,`Window80.possibleFence]
#eval followsBody `FourRim79.fiveOuter [`FourRim79.allClear,`FourRim79.cover,`FourRim79.mapped,`Rename79.raiseFloor,`Rename79.eliminate,`Rename79.screen,`Rename79.another,`Rename79.transport,`Rename79.checkSound,`Linear78.reject,`Batch79.collect,`Batch79.pieces,`Cases79.K7D036.batch,`Cases79.K7D036.clear,`Cases79.K7D037P0C0.batch,`Cases79.K7D037P0C2.batch,`Cases79.K7D037P0C3.batch,`Cases79.K7D037P0C4.batch,`Cases79.K7D037P1C0.batch,`Cases79.K7D037P1C1.batch,`Cases79.K7D037P1C2.batch,`Cases79.K7D037P1C3.batch,`Cases79.K7D037P1C4.batch,`Cases79.K7D037P1C7.batch,`Cases79.K7D037P1C8.batch,`Cases79.K7D037P2.batch,`Cases79.K7D037P3C0.batch,`Cases79.K7D037P3C2.batch,`Cases79.K7D037P3C3.batch,`Cases79.K7D037P4.batch,`Cases79.K7D037P5.batch,`Cases79.K7D037P6.batch,`Cases79.K7D037.clear,`Cases79.K7D038P0.batch,`Cases79.K7D038P1.batch,`Cases79.K7D038P2.batch,`Cases79.K7D038P3C0.batch,`Cases79.K7D038P3C5.batch,`Cases79.K7D038P3C9.batch,`Cases79.K7D038P3C10.batch,`Cases79.K7D038P3C11.batch,`Cases79.K7D038P3C12.batch,`Cases79.K7D038P3C13.batch,`Cases79.K7D038P3C14.batch,`Cases79.K7D038P3C15.batch,`Cases79.K7D038P3C16.batch,`Cases79.K7D038P3C19.batch,`Cases79.K7D038P4C0.batch,`Cases79.K7D038P4C1.batch,`Cases79.K7D038P4C2.batch,`Cases79.K7D038P4C3.batch,`Cases79.K7D038P4C4.batch,`Cases79.K7D038P5.batch,`Cases79.K7D038P6C0.batch,`Cases79.K7D038P6C1.batch,`Cases79.K7D038P6C2.batch,`Cases79.K7D038P6C3.batch,`Cases79.K7D038P6C5.batch,`Cases79.K7D038P6C8.batch,`Cases79.K7D038.clear,`Cases79.K7D039.batch,`Cases79.K7D039.clear,`Cases79.K7D040.batch,`Cases79.K7D040.clear]
#eval followsBody `FourRim79.twoInner [`FourRim79.fiveOuter,`Dual69.extract]
#eval followsBody `FourRim79.residual [`FourRim79.fiveOuter,`Rebuild77.recoverList,`Rebuild77.pieceSound]
#eval followsBody `Ledger81.matchesAll [`Ledger81.confirmed,`Ledger81.matched,`Ledger81.every,`Ledger81.valid0,`Ledger81.valid1,`Ledger81.valid2,`Ledger81.valid3,`Ledger81.valid4,`Ledger81.valid5,`Ledger81.valid6,`Ledger81.valid7,`Ledger81.valid8,`Ledger81.valid9,`Ledger81.valid10,`Ledger81.valid11,`Ledger81.valid12,`Ledger81.valid13,`Ledger81.valid14,`Ledger81.valid15,`Ledger81.valid16,`Ledger81.valid17,`Ledger81.valid18,`Ledger81.valid19,`Ledger81.valid20,`Ledger81.valid21,`Ledger81.valid22]
#eval followsBody `Ledger81.used [`Ledger81.allSeen]
#eval followsBody `Flux82.atLeastFour [`Flux82.limits,`Flux82.cap,`Flux82.localCap,`Flux82.balance,`Flux82.contribution,`Flux82.across,`Flux82.ports]
#eval followsBody `Quads83.fiveNodes [`Flux82.atLeastFour,`Flux82.nineCase,`Flux82.coreEverywhere,`Quads83.impossible,`Quads83.normal,`Quads83.parity,`Quads83.allRim,`Quads83.even,`Quads83.odd,`Cases79.K9D517.clear,`Cases79.K9D517.batch,`Linear78.reject,`Rename79.transport]
#eval followsBody `Blocks84.allOuter [`Blocks84.seven,`Blocks84.eight,`Blocks84.discard,`Blocks84.reduction,`Blocks84.covered,`Blocks84.shape,`Blocks84.fromData,`Blocks84.transfer,`Via7.encoded,`Via8.encoded,`Cases79.K7D700P0.batch,`Cases79.K7D700P1.batch,`Cases79.K7D700P2.batch,`Cases79.K7D700.clear,`Cases79.K7D701P0.batch,`Cases79.K7D701P1.batch,`Cases79.K7D701P2.batch,`Cases79.K7D701P3.batch,`Cases79.K7D701P4.batch,`Cases79.K7D701P5.batch,`Cases79.K7D701P6.batch,`Cases79.K7D701P7.batch,`Cases79.K7D701P8.batch,`Cases79.K7D701.clear,`Cases79.K7D702P0.batch,`Cases79.K7D702P1.batch,`Cases79.K7D702P2.batch,`Cases79.K7D702P3.batch,`Cases79.K7D702P4.batch,`Cases79.K7D702P5.batch,`Cases79.K7D702P6.batch,`Cases79.K7D702P7.batch,`Cases79.K7D702P8.batch,`Cases79.K7D702.clear,`Cases79.K8D700P0.batch,`Cases79.K8D700P1.batch,`Cases79.K8D700P2.batch,`Cases79.K8D700.clear,`Cases79.K8D701P0.batch,`Cases79.K8D701P1.batch,`Cases79.K8D701P2.batch,`Cases79.K8D701.clear,`Cases79.K8D702P0.batch,`Cases79.K8D702P1.batch,`Cases79.K8D702P2.batch,`Cases79.K8D702.clear,`Cases79.K8D703P0.batch,`Cases79.K8D703P1.batch,`Cases79.K8D703P2.batch,`Cases79.K8D703P3.batch,`Cases79.K8D703P4.batch,`Cases79.K8D703P5.batch,`Cases79.K8D703P6.batch,`Cases79.K8D703P7.batch,`Cases79.K8D703P8.batch,`Cases79.K8D703.clear]
#eval followsBody `Screening85.survivesFilter [`FourRim79.fiveOuter,`Blocks84.allOuter,`Quads83.fiveNodes,`Flux82.refined,`Flux82.totalSize]
#eval followsBody `Screening85.search [`Screening85.survivesFilter,`Screening85.realized,`Rename79.transport,`Polygon72.disks,`Rebuild77.recoverList,`Transfer76.placed]
#eval followsBody `Screening85.smaller [`Screening85.search,`Linear78.reject]
#eval followsBody `Screening85.nine [`Screening85.coverage,`Screening85.search,`Window80.valid,`Transfer76.save,`Ledger81.matchesAll,`ContactOrder.fromCoverage]
#eval followsBody `Tree88.reduce [`Tree88.fiveNodes,`Tree88.impossible,`Tree88.full,`Tree88.allGroups,`Tree88.clear,`Blocks84.eight,`Screening85.survivesFilter,`Screening85.realized,`Linear78.reject,`Cases79.K8D037.batch,`Cases79.K8D037.clear,`Cases79.K8D041.batch,`Cases79.K8D041.clear,`Cases79.K8D043.batch,`Cases79.K8D043.clear,`Cases79.K8D045.batch,`Cases79.K8D045.clear,`Cases79.K8D046.batch,`Cases79.K8D046.clear,`Cases79.K8D047.batch,`Cases79.K8D047.clear,`Cases79.K8D048.batch,`Cases79.K8D048.clear,`Cases79.K8D049.batch,`Cases79.K8D049.clear,`Cases79.K8D051.batch,`Cases79.K8D051.clear,`Cases79.K8D053.batch,`Cases79.K8D053.clear,`Cases79.K8D054.batch,`Cases79.K8D054.clear,`Cases79.K8D055.batch,`Cases79.K8D055.clear,`Cases79.K8D057.batch,`Cases79.K8D057.clear,`Cases79.K8D058.batch,`Cases79.K8D058.clear,`Cases79.K8D059.batch,`Cases79.K8D059.clear,`Cases79.K8D329.batch,`Cases79.K8D329.clear,`Cases79.K8D333.batch,`Cases79.K8D333.clear,`Cases79.K8D335.batch,`Cases79.K8D335.clear,`Cases79.K8D337.batch,`Cases79.K8D337.clear,`Cases79.K8D338.batch,`Cases79.K8D338.clear,`Cases79.K8D339.batch,`Cases79.K8D339.clear,`Cases79.K8D340.batch,`Cases79.K8D340.clear,`Cases79.K8D341.batch,`Cases79.K8D341.clear,`Cases79.K8D342.batch,`Cases79.K8D342.clear,`Cases79.K8D343.batch,`Cases79.K8D343.clear,`Tree88.batch0,`Tree88.batch1,`Tree88.batch2,`Tree88.batch3,`Tree88.batch4,`Tree88.batch5,`Tree88.batch6,`Tree88.batch7,`Tree88.batch8,`Tree88.batch9,`Tree88.batch10,`Tree88.batch11,`Tree88.batch12,`Tree88.batch13,`Tree88.batch14,`Tree88.batch15,`Tree88.batch16,`Tree88.batch17,`Tree88.batch18,`Tree88.batch19,`Tree88.batch20,`Tree88.batch21]
#eval followsBody `Leaf89.reduce [`Leaf89.fiveNodes,`Leaf89.impossible,`Leaf89.full,`Leaf89.allGroups,`Leaf89.clear,`Twin89.excluded,`Twin89.impossible,`Twin89.level,`Twin89.leftArea,`Twin89.rightArea,`Floor69.shortMass,`Blocks84.seven,`Screening85.realized,`Linear78.remainder,`Cases79.K7D004.batch,`Cases79.K7D004.clear,`Cases79.K7D005.batch,`Cases79.K7D005.clear,`Cases79.K7D006.batch,`Cases79.K7D006.clear,`Cases79.K7D007.batch,`Cases79.K7D007.clear,`Cases79.K7D008.batch,`Cases79.K7D008.clear,`Cases79.K7D009.batch,`Cases79.K7D009.clear,`Cases79.K7D010.batch,`Cases79.K7D010.clear,`Cases79.K7D048.batch,`Cases79.K7D048.clear,`Cases79.K7D049.batch,`Cases79.K7D049.clear,`Cases79.K7D050.batch,`Cases79.K7D050.clear,`Cases79.K7D051.batch,`Cases79.K7D051.clear,`Cases79.K7D052.batch,`Cases79.K7D052.clear,`Leaf89.batch0,`Leaf89.batch1,`Leaf89.batch2,`Leaf89.batch3,`Leaf89.batch4,`Leaf89.batch5,`Leaf89.batch6]
#eval followsBody `Intervals86.excluded [`Window80.impossible,`Intervals86.passed0,`Intervals86.passed1,`Intervals86.passed2,`Intervals86.passed3,`Intervals86.passed4,`Intervals86.passed5,`Intervals86.passed6,`Intervals86.passed7,`Intervals86.passed8,`Intervals86.passed9,`Intervals86.passed10,`Intervals86.passed11,`Intervals86.passed12,`Intervals86.passed13,`Intervals86.passed14,`Intervals86.passed15,`Intervals86.passed16,`Intervals86.passed17,`Intervals86.passed18,`Intervals86.passed19,`Intervals86.passed20,`Intervals86.passed21,`Intervals86.passed22,`Intervals86.passed23]
#eval followsBody `Orbit87.nine [`Screening85.nine,`Orbit87.passed,`Orbit87.valid0,`Orbit87.valid1,`Orbit87.valid2,`Orbit87.valid3,`Orbit87.valid4]
#eval followsBody `Intervals87.excluded [`Window80.impossible,`Intervals87.passed0,`Intervals87.passed1,`Intervals87.passed2,`Intervals87.passed3,`Intervals87.passed4,`Intervals87.passed5,`Intervals87.passed6,`Intervals87.passed7,`Intervals87.passed8,`Intervals87.passed9,`Intervals87.passed10,`Intervals87.passed11,`Intervals87.passed12,`Intervals87.passed13]
#eval followsBody `NodeFloor90.minimum [`Tree88.fiveNodes,`Leaf89.fiveNodes,`Quads83.fiveNodes]
#eval followsBody `NodeFloor90.contacts [`NodeFloor90.minimum,`Dual69.extract]
#eval followsBody `NodeFloor90.sevenRim [`Leaf89.fiveNodes,`NodeFloor90.trivalent]
#eval followsBody `NodeFloor90.ranges [`NodeFloor90.minimum,`Flux82.refined,`FourRim79.fiveOuter]
#check Linear78.valBasis
#print axioms Linear78.valBasis
#check Linear78.valAdd
#print axioms Linear78.valAdd
#check Linear78.termBound
#print axioms Linear78.termBound
#check Linear78.valBound
#print axioms Linear78.valBound
#check Linear78.valFixed
#print axioms Linear78.valFixed
#check Linear78.valCoord
#print axioms Linear78.valCoord
#check Linear78.valPlus
#print axioms Linear78.valPlus
#check Linear78.valSub
#print axioms Linear78.valSub
#check Linear78.valTimes
#print axioms Linear78.valTimes
#check Linear78.holdsZero
#print axioms Linear78.holdsZero
#check Linear78.positiveSum
#print axioms Linear78.positiveSum
#check Linear78.impossible
#print axioms Linear78.impossible
#check Linear78.locEq
#print axioms Linear78.locEq
#check Linear78.interior
#print axioms Linear78.interior
#check Linear78.xCoord
#print axioms Linear78.xCoord
#check Linear78.yCoord
#print axioms Linear78.yCoord
#check Linear78.valNormal
#print axioms Linear78.valNormal
#check Linear78.flattenCongr
#print axioms Linear78.flattenCongr
#check Linear78.locateAll
#print axioms Linear78.locateAll
#check Linear78.siteAt
#print axioms Linear78.siteAt
#check Linear78.valUpper
#print axioms Linear78.valUpper
#check Linear78.valOffset
#print axioms Linear78.valOffset
#check Linear78.valArc
#print axioms Linear78.valArc
#check Linear78.arcValid
#print axioms Linear78.arcValid
#check Linear78.capValid
#print axioms Linear78.capValid
#check Linear78.segmentValid
#print axioms Linear78.segmentValid
#check Linear78.liftEdge
#print axioms Linear78.liftEdge
#check Linear78.liftDot
#print axioms Linear78.liftDot
#check Linear78.liftArea
#print axioms Linear78.liftArea
#check Linear78.evalTangent
#print axioms Linear78.evalTangent
#check Linear78.tangentBound
#print axioms Linear78.tangentBound
#check Linear78.atScale
#print axioms Linear78.atScale
#check Linear78.tangentValid
#print axioms Linear78.tangentValid
#check Linear78.widthBound
#print axioms Linear78.widthBound
#check Linear78.spanValid
#print axioms Linear78.spanValid
#check Linear78.pairResult
#print axioms Linear78.pairResult
#check Linear78.givenSome
#print axioms Linear78.givenSome
#check Linear78.safe
#print axioms Linear78.safe
#check Linear78.safeSum
#print axioms Linear78.safeSum
#check Linear78.reject
#print axioms Linear78.reject
#check Linear78.retain
#print axioms Linear78.retain
#check Linear78.remainder
#print axioms Linear78.remainder
#check Linear78.discharge
#print axioms Linear78.discharge
#check Linear78.smaller
#print axioms Linear78.smaller
#check Linear78.ninth
#print axioms Linear78.ninth
#check Window80.project
#print axioms Window80.project
#check Window80.reduced
#print axioms Window80.reduced
#check Window80.gap
#print axioms Window80.gap
#check Window80.index
#print axioms Window80.index
#check Window80.possibleFence
#print axioms Window80.possibleFence
#check Window80.impossible
#print axioms Window80.impossible
#check Window80.valid
#print axioms Window80.valid
#check Window80.necessary
#print axioms Window80.necessary
#check Window80.sufficient
#print axioms Window80.sufficient
#check Rename79.place
#print axioms Rename79.place
#check Rename79.labelAt
#print axioms Rename79.labelAt
#check Rename79.labelLt
#print axioms Rename79.labelLt
#check Rename79.unique
#print axioms Rename79.unique
#check Rename79.shiftLabel
#print axioms Rename79.shiftLabel
#check Rename79.cyclic
#print axioms Rename79.cyclic
#check Rename79.allNames
#print axioms Rename79.allNames
#check Rename79.allBoxes
#print axioms Rename79.allBoxes
#check Rename79.permute
#print axioms Rename79.permute
#check Rename79.sizePos
#print axioms Rename79.sizePos
#check Rename79.reindex
#print axioms Rename79.reindex
#check Rename79.labels
#print axioms Rename79.labels
#check Rename79.happens
#print axioms Rename79.happens
#check Rename79.edgesSame
#print axioms Rename79.edgesSame
#check Rename79.regular
#print axioms Rename79.regular
#check Batch79.branches
#print axioms Batch79.branches
#check Batch79.locate
#print axioms Batch79.locate
#check Batch79.findProof
#print axioms Batch79.findProof
#check Batch79.assemble
#print axioms Batch79.assemble
#check Batch79.direct
#print axioms Batch79.direct
#check Rename79.transport
#print axioms Rename79.transport
#check Rename79.run
#print axioms Rename79.run
#check Rename79.another
#print axioms Rename79.another
#check Batch79.prefixCover
#print axioms Batch79.prefixCover
#check Batch79.sections
#print axioms Batch79.sections
#check Batch79.eitherWay
#print axioms Batch79.eitherWay
#check Batch79.usesPart
#print axioms Batch79.usesPart
#check Batch79.pieces
#print axioms Batch79.pieces
#check Batch79.collect
#print axioms Batch79.collect
#check Rename79.checkSound
#print axioms Rename79.checkSound
#check Rename79.checkedCover
#print axioms Rename79.checkedCover
#check Rename79.screen
#print axioms Rename79.screen
#check Rename79.eliminate
#print axioms Rename79.eliminate
#check Rename79.raiseFloor
#print axioms Rename79.raiseFloor
#check FourRim79.mapped
#print axioms FourRim79.mapped
#check FourRim79.cover
#print axioms FourRim79.cover
#check Cases79.K7D036.batch
#print axioms Cases79.K7D036.batch
#check Cases79.K7D036.clear
#print axioms Cases79.K7D036.clear
#check Cases79.K7D037Root.count
#print axioms Cases79.K7D037Root.count
#check Cases79.K7D037P0C0.batch
#print axioms Cases79.K7D037P0C0.batch
#check Cases79.K7D037P0C2.batch
#print axioms Cases79.K7D037P0C2.batch
#check Cases79.K7D037P0C3.batch
#print axioms Cases79.K7D037P0C3.batch
#check Cases79.K7D037P0C4.batch
#print axioms Cases79.K7D037P0C4.batch
#check Cases79.K7D037P0.passed
#print axioms Cases79.K7D037P0.passed
#check Cases79.K7D037P1C0.batch
#print axioms Cases79.K7D037P1C0.batch
#check Cases79.K7D037P1C1.batch
#print axioms Cases79.K7D037P1C1.batch
#check Cases79.K7D037P1C2.batch
#print axioms Cases79.K7D037P1C2.batch
#check Cases79.K7D037P1C3.batch
#print axioms Cases79.K7D037P1C3.batch
#check Cases79.K7D037P1C4.batch
#print axioms Cases79.K7D037P1C4.batch
#check Cases79.K7D037P1C7.batch
#print axioms Cases79.K7D037P1C7.batch
#check Cases79.K7D037P1C8.batch
#print axioms Cases79.K7D037P1C8.batch
#check Cases79.K7D037P1.passed
#print axioms Cases79.K7D037P1.passed
#check Cases79.K7D037P2.batch
#print axioms Cases79.K7D037P2.batch
#check Cases79.K7D037P3C0.batch
#print axioms Cases79.K7D037P3C0.batch
#check Cases79.K7D037P3C2.batch
#print axioms Cases79.K7D037P3C2.batch
#check Cases79.K7D037P3C3.batch
#print axioms Cases79.K7D037P3C3.batch
#check Cases79.K7D037P3.passed
#print axioms Cases79.K7D037P3.passed
#check Cases79.K7D037P4.batch
#print axioms Cases79.K7D037P4.batch
#check Cases79.K7D037P5.batch
#print axioms Cases79.K7D037P5.batch
#check Cases79.K7D037P6.batch
#print axioms Cases79.K7D037P6.batch
#check Cases79.K7D037.clear
#print axioms Cases79.K7D037.clear
#check Cases79.K7D038Root.count
#print axioms Cases79.K7D038Root.count
#check Cases79.K7D038P0.batch
#print axioms Cases79.K7D038P0.batch
#check Cases79.K7D038P1.batch
#print axioms Cases79.K7D038P1.batch
#check Cases79.K7D038P2.batch
#print axioms Cases79.K7D038P2.batch
#check Cases79.K7D038P3C0.batch
#print axioms Cases79.K7D038P3C0.batch
#check Cases79.K7D038P3C5.batch
#print axioms Cases79.K7D038P3C5.batch
#check Cases79.K7D038P3C9.batch
#print axioms Cases79.K7D038P3C9.batch
#check Cases79.K7D038P3C10.batch
#print axioms Cases79.K7D038P3C10.batch
#check Cases79.K7D038P3C11.batch
#print axioms Cases79.K7D038P3C11.batch
#check Cases79.K7D038P3C12.batch
#print axioms Cases79.K7D038P3C12.batch
#check Cases79.K7D038P3C13.batch
#print axioms Cases79.K7D038P3C13.batch
#check Cases79.K7D038P3C14.batch
#print axioms Cases79.K7D038P3C14.batch
#check Cases79.K7D038P3C15.batch
#print axioms Cases79.K7D038P3C15.batch
#check Cases79.K7D038P3C16.batch
#print axioms Cases79.K7D038P3C16.batch
#check Cases79.K7D038P3C19.batch
#print axioms Cases79.K7D038P3C19.batch
#check Cases79.K7D038P3.passed
#print axioms Cases79.K7D038P3.passed
#check Cases79.K7D038P4C0.batch
#print axioms Cases79.K7D038P4C0.batch
#check Cases79.K7D038P4C1.batch
#print axioms Cases79.K7D038P4C1.batch
#check Cases79.K7D038P4C2.batch
#print axioms Cases79.K7D038P4C2.batch
#check Cases79.K7D038P4C3.batch
#print axioms Cases79.K7D038P4C3.batch
#check Cases79.K7D038P4C4.batch
#print axioms Cases79.K7D038P4C4.batch
#check Cases79.K7D038P4.passed
#print axioms Cases79.K7D038P4.passed
#check Cases79.K7D038P5.batch
#print axioms Cases79.K7D038P5.batch
#check Cases79.K7D038P6C0.batch
#print axioms Cases79.K7D038P6C0.batch
#check Cases79.K7D038P6C1.batch
#print axioms Cases79.K7D038P6C1.batch
#check Cases79.K7D038P6C2.batch
#print axioms Cases79.K7D038P6C2.batch
#check Cases79.K7D038P6C3.batch
#print axioms Cases79.K7D038P6C3.batch
#check Cases79.K7D038P6C5.batch
#print axioms Cases79.K7D038P6C5.batch
#check Cases79.K7D038P6C8.batch
#print axioms Cases79.K7D038P6C8.batch
#check Cases79.K7D038P6.passed
#print axioms Cases79.K7D038P6.passed
#check Cases79.K7D038.clear
#print axioms Cases79.K7D038.clear
#check Cases79.K7D039.batch
#print axioms Cases79.K7D039.batch
#check Cases79.K7D039.clear
#print axioms Cases79.K7D039.clear
#check Cases79.K7D040.batch
#print axioms Cases79.K7D040.batch
#check Cases79.K7D040.clear
#print axioms Cases79.K7D040.clear
#check FourRim79.allClear
#print axioms FourRim79.allClear
#check FourRim79.fiveOuter
#print axioms FourRim79.fiveOuter
#check FourRim79.twoInner
#print axioms FourRim79.twoInner
#check FourRim79.sevenJunctions
#print axioms FourRim79.sevenJunctions
#check FourRim79.residual
#print axioms FourRim79.residual
#check FourRim79.enough
#print axioms FourRim79.enough
#check Flux82.singleAxis
#print axioms Flux82.singleAxis
#check Flux82.localCap
#print axioms Flux82.localCap
#check Flux82.times
#print axioms Flux82.times
#check Flux82.entry
#print axioms Flux82.entry
#check Flux82.ports
#print axioms Flux82.ports
#check Flux82.across
#print axioms Flux82.across
#check Flux82.spoke
#print axioms Flux82.spoke
#check Flux82.contribution
#print axioms Flux82.contribution
#check Flux82.balance
#print axioms Flux82.balance
#check Flux82.cap
#print axioms Flux82.cap
#check Flux82.saturated
#print axioms Flux82.saturated
#check Flux82.limits
#print axioms Flux82.limits
#check Flux82.atLeastFour
#print axioms Flux82.atLeastFour
#check Flux82.nineCase
#print axioms Flux82.nineCase
#check Flux82.coreEverywhere
#print axioms Flux82.coreEverywhere
#check Flux82.countLabels
#print axioms Flux82.countLabels
#check Quads83.eqLen
#print axioms Quads83.eqLen
#check Quads83.rotate
#print axioms Quads83.rotate
#check Quads83.centered
#print axioms Quads83.centered
#check Quads83.inLinks
#print axioms Quads83.inLinks
#check Quads83.cycleAll
#print axioms Quads83.cycleAll
#check Quads83.consecutiveEverywhere
#print axioms Quads83.consecutiveEverywhere
#check Cases79.K9D517.batch
#print axioms Cases79.K9D517.batch
#check Cases79.K9D517.clear
#print axioms Cases79.K9D517.clear
#check Quads83.chainCons
#print axioms Quads83.chainCons
#check Quads83.startIn
#print axioms Quads83.startIn
#check Quads83.noConsecutive
#print axioms Quads83.noConsecutive
#check Quads83.present
#print axioms Quads83.present
#check Quads83.parity
#print axioms Quads83.parity
#check Quads83.sameCycle
#print axioms Quads83.sameCycle
#check Quads83.transfer
#print axioms Quads83.transfer
#check Quads83.even
#print axioms Quads83.even
#check Quads83.odd
#print axioms Quads83.odd
#check Quads83.normal
#print axioms Quads83.normal
#check Quads83.hasLabel
#print axioms Quads83.hasLabel
#check Quads83.allRim
#print axioms Quads83.allRim
#check Quads83.allQuads
#print axioms Quads83.allQuads
#check Quads83.impossible
#print axioms Quads83.impossible
#check Quads83.fiveNodes
#print axioms Quads83.fiveNodes
#check Quads83.nine
#print axioms Quads83.nine
#check Blocks84.nextPair
#print axioms Blocks84.nextPair
#check Blocks84.menuOf
#print axioms Blocks84.menuOf
#check Blocks84.matchesRest
#print axioms Blocks84.matchesRest
#check Blocks84.fromData
#print axioms Blocks84.fromData
#check Blocks84.spin3
#print axioms Blocks84.spin3
#check Blocks84.spin5
#print axioms Blocks84.spin5
#check Blocks84.origin
#print axioms Blocks84.origin
#check Blocks84.edgePerm
#print axioms Blocks84.edgePerm
#check Blocks84.size
#print axioms Blocks84.size
#check Blocks84.lengthSum
#print axioms Blocks84.lengthSum
#check Blocks84.inside
#print axioms Blocks84.inside
#check Blocks84.exactArcs
#print axioms Blocks84.exactArcs
#check Blocks84.covered
#print axioms Blocks84.covered
#check Blocks84.transfer
#print axioms Blocks84.transfer
#check Flux82.refined
#print axioms Flux82.refined
#check Flux82.wordsTotal
#print axioms Flux82.wordsTotal
#check Flux82.bound
#print axioms Flux82.bound
#check Flux82.totalSize
#print axioms Flux82.totalSize
#check Flux82.smallValence
#print axioms Flux82.smallValence
#check Blocks84.hasLabel
#print axioms Blocks84.hasLabel
#check Blocks84.allRim
#print axioms Blocks84.allRim
#check Blocks84.shape
#print axioms Blocks84.shape
#check Blocks84.reduction
#print axioms Blocks84.reduction
#check Blocks84.discard
#print axioms Blocks84.discard
#check Blocks84.alternative
#print axioms Blocks84.alternative
#check Cases79.K7D700Root.count
#print axioms Cases79.K7D700Root.count
#check Cases79.K7D701Root.count
#print axioms Cases79.K7D701Root.count
#check Cases79.K7D702Root.count
#print axioms Cases79.K7D702Root.count
#check Via7.encoded
#print axioms Via7.encoded
#check Via7.proof
#print axioms Via7.proof
#check Cases79.K8D700Root.count
#print axioms Cases79.K8D700Root.count
#check Cases79.K8D701Root.count
#print axioms Cases79.K8D701Root.count
#check Cases79.K8D702Root.count
#print axioms Cases79.K8D702Root.count
#check Cases79.K8D703Root.count
#print axioms Cases79.K8D703Root.count
#check Via8.encoded
#print axioms Via8.encoded
#check Via8.proof
#print axioms Via8.proof
#check Cases79.K7D700P0.batch
#print axioms Cases79.K7D700P0.batch
#check Cases79.K7D700P1.batch
#print axioms Cases79.K7D700P1.batch
#check Cases79.K7D700P2.batch
#print axioms Cases79.K7D700P2.batch
#check Cases79.K7D700.clear
#print axioms Cases79.K7D700.clear
#check Cases79.K7D701P0.batch
#print axioms Cases79.K7D701P0.batch
#check Cases79.K7D701P1.batch
#print axioms Cases79.K7D701P1.batch
#check Cases79.K7D701P2.batch
#print axioms Cases79.K7D701P2.batch
#check Cases79.K7D701P3.batch
#print axioms Cases79.K7D701P3.batch
#check Cases79.K7D701P4.batch
#print axioms Cases79.K7D701P4.batch
#check Cases79.K7D701P5.batch
#print axioms Cases79.K7D701P5.batch
#check Cases79.K7D701P6.batch
#print axioms Cases79.K7D701P6.batch
#check Cases79.K7D701P7.batch
#print axioms Cases79.K7D701P7.batch
#check Cases79.K7D701P8.batch
#print axioms Cases79.K7D701P8.batch
#check Cases79.K7D701.clear
#print axioms Cases79.K7D701.clear
#check Cases79.K7D702P0.batch
#print axioms Cases79.K7D702P0.batch
#check Cases79.K7D702P1.batch
#print axioms Cases79.K7D702P1.batch
#check Cases79.K7D702P2.batch
#print axioms Cases79.K7D702P2.batch
#check Cases79.K7D702P3.batch
#print axioms Cases79.K7D702P3.batch
#check Cases79.K7D702P4.batch
#print axioms Cases79.K7D702P4.batch
#check Cases79.K7D702P5.batch
#print axioms Cases79.K7D702P5.batch
#check Cases79.K7D702P6.batch
#print axioms Cases79.K7D702P6.batch
#check Cases79.K7D702P7.batch
#print axioms Cases79.K7D702P7.batch
#check Cases79.K7D702P8.batch
#print axioms Cases79.K7D702P8.batch
#check Cases79.K7D702.clear
#print axioms Cases79.K7D702.clear
#check Cases79.K8D700P0.batch
#print axioms Cases79.K8D700P0.batch
#check Cases79.K8D700P1.batch
#print axioms Cases79.K8D700P1.batch
#check Cases79.K8D700P2.batch
#print axioms Cases79.K8D700P2.batch
#check Cases79.K8D700.clear
#print axioms Cases79.K8D700.clear
#check Cases79.K8D701P0.batch
#print axioms Cases79.K8D701P0.batch
#check Cases79.K8D701P1.batch
#print axioms Cases79.K8D701P1.batch
#check Cases79.K8D701P2.batch
#print axioms Cases79.K8D701P2.batch
#check Cases79.K8D701.clear
#print axioms Cases79.K8D701.clear
#check Cases79.K8D702P0.batch
#print axioms Cases79.K8D702P0.batch
#check Cases79.K8D702P1.batch
#print axioms Cases79.K8D702P1.batch
#check Cases79.K8D702P2.batch
#print axioms Cases79.K8D702P2.batch
#check Cases79.K8D702.clear
#print axioms Cases79.K8D702.clear
#check Cases79.K8D703P0.batch
#print axioms Cases79.K8D703P0.batch
#check Cases79.K8D703P1.batch
#print axioms Cases79.K8D703P1.batch
#check Cases79.K8D703P2.batch
#print axioms Cases79.K8D703P2.batch
#check Cases79.K8D703P3.batch
#print axioms Cases79.K8D703P3.batch
#check Cases79.K8D703P4.batch
#print axioms Cases79.K8D703P4.batch
#check Cases79.K8D703P5.batch
#print axioms Cases79.K8D703P5.batch
#check Cases79.K8D703P6.batch
#print axioms Cases79.K8D703P6.batch
#check Cases79.K8D703P7.batch
#print axioms Cases79.K8D703P7.batch
#check Cases79.K8D703P8.batch
#print axioms Cases79.K8D703P8.batch
#check Cases79.K8D703.clear
#print axioms Cases79.K8D703.clear
#check Blocks84.sevenClear
#print axioms Blocks84.sevenClear
#check Blocks84.eightClear
#print axioms Blocks84.eightClear
#check Blocks84.seven
#print axioms Blocks84.seven
#check Blocks84.eight
#print axioms Blocks84.eight
#check Blocks84.allOuter
#print axioms Blocks84.allOuter
#check Screening85.complete
#print axioms Screening85.complete
#check Ledger81.matched
#print axioms Ledger81.matched
#check Ledger81.every
#print axioms Ledger81.every
#check Ledger81.finish
#print axioms Ledger81.finish
#check Ledger81.valid0
#print axioms Ledger81.valid0
#check Ledger81.valid1
#print axioms Ledger81.valid1
#check Ledger81.valid2
#print axioms Ledger81.valid2
#check Ledger81.valid3
#print axioms Ledger81.valid3
#check Ledger81.valid4
#print axioms Ledger81.valid4
#check Ledger81.valid5
#print axioms Ledger81.valid5
#check Ledger81.valid6
#print axioms Ledger81.valid6
#check Ledger81.valid7
#print axioms Ledger81.valid7
#check Ledger81.valid8
#print axioms Ledger81.valid8
#check Ledger81.valid9
#print axioms Ledger81.valid9
#check Ledger81.valid10
#print axioms Ledger81.valid10
#check Ledger81.valid11
#print axioms Ledger81.valid11
#check Ledger81.valid12
#print axioms Ledger81.valid12
#check Ledger81.valid13
#print axioms Ledger81.valid13
#check Ledger81.valid14
#print axioms Ledger81.valid14
#check Ledger81.valid15
#print axioms Ledger81.valid15
#check Ledger81.valid16
#print axioms Ledger81.valid16
#check Ledger81.valid17
#print axioms Ledger81.valid17
#check Ledger81.valid18
#print axioms Ledger81.valid18
#check Ledger81.valid19
#print axioms Ledger81.valid19
#check Ledger81.valid20
#print axioms Ledger81.valid20
#check Ledger81.valid21
#print axioms Ledger81.valid21
#check Ledger81.valid22
#print axioms Ledger81.valid22
#check Ledger81.counted
#print axioms Ledger81.counted
#check Ledger81.allSeen
#print axioms Ledger81.allSeen
#check Ledger81.used
#print axioms Ledger81.used
#check Ledger81.confirmed
#print axioms Ledger81.confirmed
#check Ledger81.matchesAll
#print axioms Ledger81.matchesAll
#check Ledger81.certificate
#print axioms Ledger81.certificate
#check Ledger81.minimum
#print axioms Ledger81.minimum
#check Screening85.fourCase
#print axioms Screening85.fourCase
#check Screening85.survivesFilter
#print axioms Screening85.survivesFilter
#check Screening85.realized
#print axioms Screening85.realized
#check Screening85.search
#print axioms Screening85.search
#check Screening85.smaller
#print axioms Screening85.smaller
#check Screening85.coverage
#print axioms Screening85.coverage
#check Screening85.nine
#print axioms Screening85.nine
#check Intervals86.passed0
#print axioms Intervals86.passed0
#check Intervals86.passed1
#print axioms Intervals86.passed1
#check Intervals86.passed2
#print axioms Intervals86.passed2
#check Intervals86.passed3
#print axioms Intervals86.passed3
#check Intervals86.passed4
#print axioms Intervals86.passed4
#check Intervals86.passed5
#print axioms Intervals86.passed5
#check Intervals86.passed6
#print axioms Intervals86.passed6
#check Intervals86.passed7
#print axioms Intervals86.passed7
#check Intervals86.passed8
#print axioms Intervals86.passed8
#check Intervals86.passed9
#print axioms Intervals86.passed9
#check Intervals86.passed10
#print axioms Intervals86.passed10
#check Intervals86.passed11
#print axioms Intervals86.passed11
#check Intervals86.passed12
#print axioms Intervals86.passed12
#check Intervals86.passed13
#print axioms Intervals86.passed13
#check Intervals86.passed14
#print axioms Intervals86.passed14
#check Intervals86.passed15
#print axioms Intervals86.passed15
#check Intervals86.passed16
#print axioms Intervals86.passed16
#check Intervals86.passed17
#print axioms Intervals86.passed17
#check Intervals86.passed18
#print axioms Intervals86.passed18
#check Intervals86.passed19
#print axioms Intervals86.passed19
#check Intervals86.passed20
#print axioms Intervals86.passed20
#check Intervals86.passed21
#print axioms Intervals86.passed21
#check Intervals86.passed22
#print axioms Intervals86.passed22
#check Intervals86.passed23
#print axioms Intervals86.passed23
#check Intervals86.allPassed
#print axioms Intervals86.allPassed
#check Intervals86.excluded
#print axioms Intervals86.excluded
#check Intervals86.incomplete
#print axioms Intervals86.incomplete
#check Intervals86.otherHalf
#print axioms Intervals86.otherHalf
#check Orbit87.valid0
#print axioms Orbit87.valid0
#check Orbit87.valid1
#print axioms Orbit87.valid1
#check Orbit87.valid2
#print axioms Orbit87.valid2
#check Orbit87.valid3
#print axioms Orbit87.valid3
#check Orbit87.valid4
#print axioms Orbit87.valid4
#check Orbit87.counted
#print axioms Orbit87.counted
#check Orbit87.passed
#print axioms Orbit87.passed
#check Orbit87.matchesAll
#print axioms Orbit87.matchesAll
#check Orbit87.both
#print axioms Orbit87.both
#check Orbit87.nine
#print axioms Orbit87.nine
#check Intervals87.passed0
#print axioms Intervals87.passed0
#check Intervals87.passed1
#print axioms Intervals87.passed1
#check Intervals87.passed2
#print axioms Intervals87.passed2
#check Intervals87.passed3
#print axioms Intervals87.passed3
#check Intervals87.passed4
#print axioms Intervals87.passed4
#check Intervals87.passed5
#print axioms Intervals87.passed5
#check Intervals87.passed6
#print axioms Intervals87.passed6
#check Intervals87.passed7
#print axioms Intervals87.passed7
#check Intervals87.passed8
#print axioms Intervals87.passed8
#check Intervals87.passed9
#print axioms Intervals87.passed9
#check Intervals87.passed10
#print axioms Intervals87.passed10
#check Intervals87.passed11
#print axioms Intervals87.passed11
#check Intervals87.passed12
#print axioms Intervals87.passed12
#check Intervals87.passed13
#print axioms Intervals87.passed13
#check Intervals87.allPassed
#print axioms Intervals87.allPassed
#check Intervals87.excluded
#print axioms Intervals87.excluded
#check Cases79.K8D037.batch
#print axioms Cases79.K8D037.batch
#check Cases79.K8D037.clear
#print axioms Cases79.K8D037.clear
#check Cases79.K8D041.batch
#print axioms Cases79.K8D041.batch
#check Cases79.K8D041.clear
#print axioms Cases79.K8D041.clear
#check Cases79.K8D043.batch
#print axioms Cases79.K8D043.batch
#check Cases79.K8D043.clear
#print axioms Cases79.K8D043.clear
#check Cases79.K8D045.batch
#print axioms Cases79.K8D045.batch
#check Cases79.K8D045.clear
#print axioms Cases79.K8D045.clear
#check Cases79.K8D046.batch
#print axioms Cases79.K8D046.batch
#check Cases79.K8D046.clear
#print axioms Cases79.K8D046.clear
#check Cases79.K8D047.batch
#print axioms Cases79.K8D047.batch
#check Cases79.K8D047.clear
#print axioms Cases79.K8D047.clear
#check Cases79.K8D048.batch
#print axioms Cases79.K8D048.batch
#check Cases79.K8D048.clear
#print axioms Cases79.K8D048.clear
#check Cases79.K8D049.batch
#print axioms Cases79.K8D049.batch
#check Cases79.K8D049.clear
#print axioms Cases79.K8D049.clear
#check Cases79.K8D051.batch
#print axioms Cases79.K8D051.batch
#check Cases79.K8D051.clear
#print axioms Cases79.K8D051.clear
#check Cases79.K8D053.batch
#print axioms Cases79.K8D053.batch
#check Cases79.K8D053.clear
#print axioms Cases79.K8D053.clear
#check Cases79.K8D054.batch
#print axioms Cases79.K8D054.batch
#check Cases79.K8D054.clear
#print axioms Cases79.K8D054.clear
#check Cases79.K8D055.batch
#print axioms Cases79.K8D055.batch
#check Cases79.K8D055.clear
#print axioms Cases79.K8D055.clear
#check Cases79.K8D057.batch
#print axioms Cases79.K8D057.batch
#check Cases79.K8D057.clear
#print axioms Cases79.K8D057.clear
#check Cases79.K8D058.batch
#print axioms Cases79.K8D058.batch
#check Cases79.K8D058.clear
#print axioms Cases79.K8D058.clear
#check Cases79.K8D059.batch
#print axioms Cases79.K8D059.batch
#check Cases79.K8D059.clear
#print axioms Cases79.K8D059.clear
#check Cases79.K8D329.batch
#print axioms Cases79.K8D329.batch
#check Cases79.K8D329.clear
#print axioms Cases79.K8D329.clear
#check Cases79.K8D333.batch
#print axioms Cases79.K8D333.batch
#check Cases79.K8D333.clear
#print axioms Cases79.K8D333.clear
#check Cases79.K8D335.batch
#print axioms Cases79.K8D335.batch
#check Cases79.K8D335.clear
#print axioms Cases79.K8D335.clear
#check Cases79.K8D337.batch
#print axioms Cases79.K8D337.batch
#check Cases79.K8D337.clear
#print axioms Cases79.K8D337.clear
#check Cases79.K8D338.batch
#print axioms Cases79.K8D338.batch
#check Cases79.K8D338.clear
#print axioms Cases79.K8D338.clear
#check Cases79.K8D339.batch
#print axioms Cases79.K8D339.batch
#check Cases79.K8D339.clear
#print axioms Cases79.K8D339.clear
#check Cases79.K8D340.batch
#print axioms Cases79.K8D340.batch
#check Cases79.K8D340.clear
#print axioms Cases79.K8D340.clear
#check Cases79.K8D341.batch
#print axioms Cases79.K8D341.batch
#check Cases79.K8D341.clear
#print axioms Cases79.K8D341.clear
#check Cases79.K8D342.batch
#print axioms Cases79.K8D342.batch
#check Cases79.K8D342.clear
#print axioms Cases79.K8D342.clear
#check Cases79.K8D343.batch
#print axioms Cases79.K8D343.batch
#check Cases79.K8D343.clear
#print axioms Cases79.K8D343.clear
#check Tree88.size
#print axioms Tree88.size
#check Tree88.allGroups
#print axioms Tree88.allGroups
#check Tree88.batch0
#print axioms Tree88.batch0
#check Tree88.batch1
#print axioms Tree88.batch1
#check Tree88.batch2
#print axioms Tree88.batch2
#check Tree88.batch3
#print axioms Tree88.batch3
#check Tree88.batch4
#print axioms Tree88.batch4
#check Tree88.batch5
#print axioms Tree88.batch5
#check Tree88.batch6
#print axioms Tree88.batch6
#check Tree88.batch7
#print axioms Tree88.batch7
#check Tree88.batch8
#print axioms Tree88.batch8
#check Tree88.batch9
#print axioms Tree88.batch9
#check Tree88.batch10
#print axioms Tree88.batch10
#check Tree88.batch11
#print axioms Tree88.batch11
#check Tree88.batch12
#print axioms Tree88.batch12
#check Tree88.batch13
#print axioms Tree88.batch13
#check Tree88.batch14
#print axioms Tree88.batch14
#check Tree88.batch15
#print axioms Tree88.batch15
#check Tree88.batch16
#print axioms Tree88.batch16
#check Tree88.batch17
#print axioms Tree88.batch17
#check Tree88.batch18
#print axioms Tree88.batch18
#check Tree88.batch19
#print axioms Tree88.batch19
#check Tree88.batch20
#print axioms Tree88.batch20
#check Tree88.batch21
#print axioms Tree88.batch21
#check Tree88.full
#print axioms Tree88.full
#check Tree88.clear
#print axioms Tree88.clear
#check Tree88.impossible
#print axioms Tree88.impossible
#check Tree88.fiveNodes
#print axioms Tree88.fiveNodes
#check Tree88.eight
#print axioms Tree88.eight
#check Tree88.reduce
#print axioms Tree88.reduce
#check Cases79.K7D004.batch
#print axioms Cases79.K7D004.batch
#check Cases79.K7D004.clear
#print axioms Cases79.K7D004.clear
#check Cases79.K7D005.batch
#print axioms Cases79.K7D005.batch
#check Cases79.K7D005.clear
#print axioms Cases79.K7D005.clear
#check Cases79.K7D006.batch
#print axioms Cases79.K7D006.batch
#check Cases79.K7D006.clear
#print axioms Cases79.K7D006.clear
#check Cases79.K7D007.batch
#print axioms Cases79.K7D007.batch
#check Cases79.K7D007.clear
#print axioms Cases79.K7D007.clear
#check Cases79.K7D008.batch
#print axioms Cases79.K7D008.batch
#check Cases79.K7D008.clear
#print axioms Cases79.K7D008.clear
#check Cases79.K7D009.batch
#print axioms Cases79.K7D009.batch
#check Cases79.K7D009.clear
#print axioms Cases79.K7D009.clear
#check Twin89.rightArea
#print axioms Twin89.rightArea
#check Twin89.leftArea
#print axioms Twin89.leftArea
#check Twin89.monotone
#print axioms Twin89.monotone
#check Twin89.unequal
#print axioms Twin89.unequal
#check Twin89.level
#print axioms Twin89.level
#check Twin89.impossible
#print axioms Twin89.impossible
#check Twin89.split
#print axioms Twin89.split
#check Twin89.decodePair
#print axioms Twin89.decodePair
#check Twin89.excluded
#print axioms Twin89.excluded
#check Cases79.K7D010.batch
#print axioms Cases79.K7D010.batch
#check Cases79.K7D010.clear
#print axioms Cases79.K7D010.clear
#check Cases79.K7D048.batch
#print axioms Cases79.K7D048.batch
#check Cases79.K7D048.clear
#print axioms Cases79.K7D048.clear
#check Cases79.K7D049.batch
#print axioms Cases79.K7D049.batch
#check Cases79.K7D049.clear
#print axioms Cases79.K7D049.clear
#check Cases79.K7D050.batch
#print axioms Cases79.K7D050.batch
#check Cases79.K7D050.clear
#print axioms Cases79.K7D050.clear
#check Cases79.K7D051.batch
#print axioms Cases79.K7D051.batch
#check Cases79.K7D051.clear
#print axioms Cases79.K7D051.clear
#check Cases79.K7D052.batch
#print axioms Cases79.K7D052.batch
#check Cases79.K7D052.clear
#print axioms Cases79.K7D052.clear
#check Leaf89.size
#print axioms Leaf89.size
#check Leaf89.allGroups
#print axioms Leaf89.allGroups
#check Leaf89.batch0
#print axioms Leaf89.batch0
#check Leaf89.batch1
#print axioms Leaf89.batch1
#check Leaf89.batch2
#print axioms Leaf89.batch2
#check Leaf89.batch3
#print axioms Leaf89.batch3
#check Leaf89.batch4
#print axioms Leaf89.batch4
#check Leaf89.batch5
#print axioms Leaf89.batch5
#check Leaf89.batch6
#print axioms Leaf89.batch6
#check Leaf89.full
#print axioms Leaf89.full
#check Leaf89.fromDirect
#print axioms Leaf89.fromDirect
#check Leaf89.clear
#print axioms Leaf89.clear
#check Leaf89.impossible
#print axioms Leaf89.impossible
#check Leaf89.fiveNodes
#print axioms Leaf89.fiveNodes
#check Leaf89.seven
#print axioms Leaf89.seven
#check Leaf89.reduce
#print axioms Leaf89.reduce
#check NodeFloor90.minimum
#print axioms NodeFloor90.minimum
#check NodeFloor90.contacts
#print axioms NodeFloor90.contacts
#check NodeFloor90.trivalent
#print axioms NodeFloor90.trivalent
#check NodeFloor90.sevenRim
#print axioms NodeFloor90.sevenRim
#check NodeFloor90.ranges
#print axioms NodeFloor90.ranges
