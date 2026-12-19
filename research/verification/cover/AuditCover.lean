import CoverConclusion
import ExactlyOnce
import Reduction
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
    if #[`RimGroup,`CyclicKey,`OrderedKey,`CatalogData,`OrbitKey,`Slice,`OrbitDomain,`CertifiedChoice,`MatchRecords,`ChangeOrder,`CoverConclusion,`LetterBounds,`ExactlyOnce,`BoundaryUnits,`SharedLength,`TotalWork,`SupportRigidity,`ContactReading,`Comparison,`NoMotion,`MirrorCells,`MirrorSites,`Preferred,`ReverseOrder,`MirrorWords,`MirrorChart,`Atlas74Data,`Atlas74B000,`Atlas74,`Atlas75Data,`Atlas75B000,`Atlas75,`Atlas76Data,`Atlas76B000,`Atlas76B001,`Atlas76B002,`Atlas76,`Atlas77Data,`Atlas77B000,`Atlas77B001,`Atlas77B002,`Atlas77B003,`Atlas77B004,`Atlas77B005,`Atlas77,`AtlasSeven,`Atlas84Data,`Atlas84B000,`Atlas84B001,`Atlas84B002,`Atlas84B003,`Atlas84B004,`Atlas84B005,`Atlas84B006,`Atlas84B007,`Atlas84B008,`Atlas84B009,`Atlas84B010,`Atlas84B011,`Atlas84,`Atlas85Data,`Atlas85B000,`Atlas85B001,`Atlas85B002,`Atlas85B003,`Atlas85B004,`Atlas85B005,`Atlas85B006,`Atlas85B007,`Atlas85B008,`Atlas85,`Atlas86Data,`Atlas86B000,`Atlas86B001,`Atlas86B002,`Atlas86B003,`Atlas86B004,`Atlas86B005,`Atlas86B006,`Atlas86B007,`Atlas86B008,`Atlas86B009,`Atlas86B010,`Atlas86B011,`Atlas86B012,`Atlas86B013,`Atlas86,`Atlas87Data,`Atlas87B000,`Atlas87B001,`Atlas87B002,`Atlas87B003,`Atlas87B004,`Atlas87B005,`Atlas87B006,`Atlas87B007,`Atlas87B008,`Atlas87B009,`Atlas87B010,`Atlas87B011,`Atlas87B012,`Atlas87B013,`Atlas87B014,`Atlas87B015,`Atlas87B016,`Atlas87B017,`Atlas87B018,`Atlas87B019,`Atlas87B020,`Atlas87B021,`Atlas87B022,`Atlas87B023,`Atlas87B024,`Atlas87B025,`Atlas87B026,`Atlas87B027,`Atlas87B028,`Atlas87,`Atlas88Data,`Atlas88B000,`Atlas88B001,`Atlas88B002,`Atlas88B003,`Atlas88B004,`Atlas88B005,`Atlas88B006,`Atlas88B007,`Atlas88B008,`Atlas88B009,`Atlas88B010,`Atlas88B011,`Atlas88B012,`Atlas88B013,`Atlas88B014,`Atlas88B015,`Atlas88B016,`Atlas88B017,`Atlas88B018,`Atlas88B019,`Atlas88B020,`Atlas88B021,`Atlas88B022,`Atlas88B023,`Atlas88B024,`Atlas88B025,`Atlas88B026,`Atlas88B027,`Atlas88B028,`Atlas88B029,`Atlas88B030,`Atlas88B031,`Atlas88B032,`Atlas88B033,`Atlas88B034,`Atlas88B035,`Atlas88B036,`Atlas88B037,`Atlas88B038,`Atlas88B039,`Atlas88B040,`Atlas88B041,`Atlas88B042,`Atlas88B043,`Atlas88B044,`Atlas88B045,`Atlas88,`AtlasEight,`AsymmetricSearch,`ChooseSide,`MirrorSearch,`BasisSeven,`BasisEight,`BasisNine,`Stabilizer7Part0,`Stabilizer7Part1,`Stabilizer7Part2,`Stabilizer7,`Stabilizer8Part0,`Stabilizer8Part1,`Stabilizer8Part2,`Stabilizer8Part3,`Stabilizer8Part4,`Stabilizer8Part5,`Stabilizer8,`Stabilizer9Part0,`Stabilizer9,`ShortLedger,`Reduction].contains name then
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
  unless modules == 188 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => #[`RimGroup,`CyclicKey,`OrderedKey,`CatalogData,`OrbitKey,`Slice,`OrbitDomain,`CertifiedChoice,`MatchRecords,`ChangeOrder,`CoverConclusion,`LetterBounds,`ExactlyOnce,`BoundaryUnits,`SharedLength,`TotalWork,`SupportRigidity,`ContactReading,`Comparison,`NoMotion,`MirrorCells,`MirrorSites,`Preferred,`ReverseOrder,`MirrorWords,`MirrorChart,`Atlas74Data,`Atlas74B000,`Atlas74,`Atlas75Data,`Atlas75B000,`Atlas75,`Atlas76Data,`Atlas76B000,`Atlas76B001,`Atlas76B002,`Atlas76,`Atlas77Data,`Atlas77B000,`Atlas77B001,`Atlas77B002,`Atlas77B003,`Atlas77B004,`Atlas77B005,`Atlas77,`AtlasSeven,`Atlas84Data,`Atlas84B000,`Atlas84B001,`Atlas84B002,`Atlas84B003,`Atlas84B004,`Atlas84B005,`Atlas84B006,`Atlas84B007,`Atlas84B008,`Atlas84B009,`Atlas84B010,`Atlas84B011,`Atlas84,`Atlas85Data,`Atlas85B000,`Atlas85B001,`Atlas85B002,`Atlas85B003,`Atlas85B004,`Atlas85B005,`Atlas85B006,`Atlas85B007,`Atlas85B008,`Atlas85,`Atlas86Data,`Atlas86B000,`Atlas86B001,`Atlas86B002,`Atlas86B003,`Atlas86B004,`Atlas86B005,`Atlas86B006,`Atlas86B007,`Atlas86B008,`Atlas86B009,`Atlas86B010,`Atlas86B011,`Atlas86B012,`Atlas86B013,`Atlas86,`Atlas87Data,`Atlas87B000,`Atlas87B001,`Atlas87B002,`Atlas87B003,`Atlas87B004,`Atlas87B005,`Atlas87B006,`Atlas87B007,`Atlas87B008,`Atlas87B009,`Atlas87B010,`Atlas87B011,`Atlas87B012,`Atlas87B013,`Atlas87B014,`Atlas87B015,`Atlas87B016,`Atlas87B017,`Atlas87B018,`Atlas87B019,`Atlas87B020,`Atlas87B021,`Atlas87B022,`Atlas87B023,`Atlas87B024,`Atlas87B025,`Atlas87B026,`Atlas87B027,`Atlas87B028,`Atlas87,`Atlas88Data,`Atlas88B000,`Atlas88B001,`Atlas88B002,`Atlas88B003,`Atlas88B004,`Atlas88B005,`Atlas88B006,`Atlas88B007,`Atlas88B008,`Atlas88B009,`Atlas88B010,`Atlas88B011,`Atlas88B012,`Atlas88B013,`Atlas88B014,`Atlas88B015,`Atlas88B016,`Atlas88B017,`Atlas88B018,`Atlas88B019,`Atlas88B020,`Atlas88B021,`Atlas88B022,`Atlas88B023,`Atlas88B024,`Atlas88B025,`Atlas88B026,`Atlas88B027,`Atlas88B028,`Atlas88B029,`Atlas88B030,`Atlas88B031,`Atlas88B032,`Atlas88B033,`Atlas88B034,`Atlas88B035,`Atlas88B036,`Atlas88B037,`Atlas88B038,`Atlas88B039,`Atlas88B040,`Atlas88B041,`Atlas88B042,`Atlas88B043,`Atlas88B044,`Atlas88B045,`Atlas88,`AtlasEight,`AsymmetricSearch,`ChooseSide,`MirrorSearch,`BasisSeven,`BasisEight,`BasisNine,`Stabilizer7Part0,`Stabilizer7Part1,`Stabilizer7Part2,`Stabilizer7,`Stabilizer8Part0,`Stabilizer8Part1,`Stabilizer8Part2,`Stabilizer8Part3,`Stabilizer8Part4,`Stabilizer8Part5,`Stabilizer8,`Stabilizer9Part0,`Stabilizer9,`ShortLedger,`Reduction].contains (env.header.moduleNames[i.toNat]!)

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
#eval followsBody `Atlas91.coversSeven [`Slice91.combine,`Slice91.chunk,`Slice91.source,`Rename79.checkList,`Atlas91.G74.enumerated,`Atlas91.G74.batch0,`Atlas91.G75.enumerated,`Atlas91.G75.batch0,`Atlas91.G76.enumerated,`Atlas91.G76.batch0,`Atlas91.G76.batch1,`Atlas91.G76.batch2,`Atlas91.G77.enumerated,`Atlas91.G77.batch0,`Atlas91.G77.batch1,`Atlas91.G77.batch2,`Atlas91.G77.batch3,`Atlas91.G77.batch4,`Atlas91.G77.batch5]
#eval followsBody `Atlas91.coversEight [`Slice91.combine,`Slice91.chunk,`Slice91.source,`Rename79.checkList,`Atlas91.G84.enumerated,`Atlas91.G84.batch0,`Atlas91.G84.batch1,`Atlas91.G84.batch2,`Atlas91.G84.batch3,`Atlas91.G84.batch4,`Atlas91.G84.batch5,`Atlas91.G84.batch6,`Atlas91.G84.batch7,`Atlas91.G84.batch8,`Atlas91.G84.batch9,`Atlas91.G84.batch10,`Atlas91.G84.batch11,`Atlas91.G85.enumerated,`Atlas91.G85.batch0,`Atlas91.G85.batch1,`Atlas91.G85.batch2,`Atlas91.G85.batch3,`Atlas91.G85.batch4,`Atlas91.G85.batch5,`Atlas91.G85.batch6,`Atlas91.G85.batch7,`Atlas91.G85.batch8,`Atlas91.G86.enumerated,`Atlas91.G86.batch0,`Atlas91.G86.batch1,`Atlas91.G86.batch2,`Atlas91.G86.batch3,`Atlas91.G86.batch4,`Atlas91.G86.batch5,`Atlas91.G86.batch6,`Atlas91.G86.batch7,`Atlas91.G86.batch8,`Atlas91.G86.batch9,`Atlas91.G86.batch10,`Atlas91.G86.batch11,`Atlas91.G86.batch12,`Atlas91.G86.batch13,`Atlas91.G87.enumerated,`Atlas91.G87.batch0,`Atlas91.G87.batch1,`Atlas91.G87.batch2,`Atlas91.G87.batch3,`Atlas91.G87.batch4,`Atlas91.G87.batch5,`Atlas91.G87.batch6,`Atlas91.G87.batch7,`Atlas91.G87.batch8,`Atlas91.G87.batch9,`Atlas91.G87.batch10,`Atlas91.G87.batch11,`Atlas91.G87.batch12,`Atlas91.G87.batch13,`Atlas91.G87.batch14,`Atlas91.G87.batch15,`Atlas91.G87.batch16,`Atlas91.G87.batch17,`Atlas91.G87.batch18,`Atlas91.G87.batch19,`Atlas91.G87.batch20,`Atlas91.G87.batch21,`Atlas91.G87.batch22,`Atlas91.G87.batch23,`Atlas91.G87.batch24,`Atlas91.G87.batch25,`Atlas91.G87.batch26,`Atlas91.G87.batch27,`Atlas91.G87.batch28,`Atlas91.G88.enumerated,`Atlas91.G88.batch0,`Atlas91.G88.batch1,`Atlas91.G88.batch2,`Atlas91.G88.batch3,`Atlas91.G88.batch4,`Atlas91.G88.batch5,`Atlas91.G88.batch6,`Atlas91.G88.batch7,`Atlas91.G88.batch8,`Atlas91.G88.batch9,`Atlas91.G88.batch10,`Atlas91.G88.batch11,`Atlas91.G88.batch12,`Atlas91.G88.batch13,`Atlas91.G88.batch14,`Atlas91.G88.batch15,`Atlas91.G88.batch16,`Atlas91.G88.batch17,`Atlas91.G88.batch18,`Atlas91.G88.batch19,`Atlas91.G88.batch20,`Atlas91.G88.batch21,`Atlas91.G88.batch22,`Atlas91.G88.batch23,`Atlas91.G88.batch24,`Atlas91.G88.batch25,`Atlas91.G88.batch26,`Atlas91.G88.batch27,`Atlas91.G88.batch28,`Atlas91.G88.batch29,`Atlas91.G88.batch30,`Atlas91.G88.batch31,`Atlas91.G88.batch32,`Atlas91.G88.batch33,`Atlas91.G88.batch34,`Atlas91.G88.batch35,`Atlas91.G88.batch36,`Atlas91.G88.batch37,`Atlas91.G88.batch38,`Atlas91.G88.batch39,`Atlas91.G88.batch40,`Atlas91.G88.batch41,`Atlas91.G88.batch42,`Atlas91.G88.batch43,`Atlas91.G88.batch44,`Atlas91.G88.batch45]
#eval followsBody `Canon92.exactlyOnce [`Canon92.nodup,`Canon92.groupWords]
#eval followsBody `Canon92.complete [`Canon92.keyIff,`Canon92.chooseRight,`Canon92.sourceBounds,`Canon92.separate]
#eval followsBody `Canon92.exhaustive [`Canon92.inCatalog,`Canon92.actual,`Canon92.changeOrder,`Canon92.align,`Polygon72.disks,`NodeFloor90.minimum,`Screening85.survivesFilter]
#eval followsBody `Canon92.nine [`Canon92.exhaustive,`Canon92.toLedger,`Orbit87.matchesAll,`Ledger81.matchesAll,`ContactOrder.fromCoverage]
#eval followsBody `Balance93.balance [`Balance93.shared,`Balance93.limit,`Balance93.internal]
#eval followsBody `Balance93.rigid [`Balance93.balance,`Balance93.inward,`Balance93.eachZero,`ContactOrder.localBound,`Balance93.translate]
#eval followsBody `Motion94.compare [`Motion94.captured,`Motion94.oneContact,`Face70.bothFaces,`Motion94.sameArea,`Balance93.identical,`Balance93.rigid]
#eval followsBody `Motion94.noMotion [`Motion94.preserves,`Transfer76.arranged,`ContactOrder.uniqueInFrame]
#eval followsBody `Motion94.realize [`Motion94.noMotion,`Motion94.compare,`Rebuild77.recoverList,`Transfer76.placed]
#eval followsBody `Mirror95.mark [`Mirror95.rimCount,`Mirror95.next,`Mirror95.sites,`Mirror95.nodeIff,`Mirror95.reflectedCut,`Mirror95.arc,`Mirror95.atIndex,`Mirror95.backward]
#eval followsBody `Mirror95.turnOver [`Mirror95.mark,`Mirror95.reflect,`Motion94.realize]
#eval followsBody `Mirror95.reduceSeven [`Mirror95.lessSeven,`Mirror95.fixedList,`Rename79.transport,`Mirror95.turnOver,`Motion94.realize,`Atlas91.coversSeven]
#eval followsBody `Mirror95.reduceEight [`Mirror95.lessEight,`Mirror95.fixedList,`Rename79.transport,`Mirror95.turnOver,`Motion94.realize,`Atlas91.coversEight]
#eval followsBody `Mirror95.reduceNine [`Mirror95.safe,`Mirror95.quotient,`Mirror95.turnOver,`Canon92.inCatalog,`Canon92.changeOrder,`Motion94.realize]
#eval followsBody `Short96.separation [`Stabilizer9.excluded,`Motion94.checked]
#eval followsBody `Checks96.minimum [`Checks96.seven,`Checks96.eight,`Checks96.smaller,`Mirror95.reduceSeven,`Mirror95.reduceEight,`SixTiles.lowerSeven,`Poly.nineMultiples,`Linear78.reject,`Motion94.checked,`Stabilizer7Part0.valid0,`Stabilizer7Part0.valid1,`Stabilizer7Part0.valid2,`Stabilizer7Part0.valid3,`Stabilizer7Part0.valid4,`Stabilizer7Part0.valid5,`Stabilizer7Part0.valid6,`Stabilizer7Part0.valid7,`Stabilizer7Part0.valid8,`Stabilizer7Part0.valid9,`Stabilizer7Part0.valid10,`Stabilizer7Part0.valid11,`Stabilizer7Part0.valid12,`Stabilizer7Part1.valid0,`Stabilizer7Part1.valid1,`Stabilizer7Part1.valid2,`Stabilizer7Part1.valid3,`Stabilizer7Part1.valid4,`Stabilizer7Part1.valid5,`Stabilizer7Part1.valid6,`Stabilizer7Part1.valid7,`Stabilizer7Part1.valid8,`Stabilizer7Part1.valid9,`Stabilizer7Part1.valid10,`Stabilizer7Part1.valid11,`Stabilizer7Part1.valid12,`Stabilizer7Part2.valid0,`Stabilizer7Part2.valid1,`Stabilizer7Part2.valid2,`Stabilizer8Part0.valid0,`Stabilizer8Part0.valid1,`Stabilizer8Part0.valid2,`Stabilizer8Part0.valid3,`Stabilizer8Part0.valid4,`Stabilizer8Part0.valid5,`Stabilizer8Part0.valid6,`Stabilizer8Part0.valid7,`Stabilizer8Part0.valid8,`Stabilizer8Part0.valid9,`Stabilizer8Part0.valid10,`Stabilizer8Part0.valid11,`Stabilizer8Part0.valid12,`Stabilizer8Part1.valid0,`Stabilizer8Part1.valid1,`Stabilizer8Part1.valid2,`Stabilizer8Part1.valid3,`Stabilizer8Part1.valid4,`Stabilizer8Part1.valid5,`Stabilizer8Part1.valid6,`Stabilizer8Part1.valid7,`Stabilizer8Part1.valid8,`Stabilizer8Part1.valid9,`Stabilizer8Part1.valid10,`Stabilizer8Part1.valid11,`Stabilizer8Part1.valid12,`Stabilizer8Part2.valid0,`Stabilizer8Part2.valid1,`Stabilizer8Part2.valid2,`Stabilizer8Part2.valid3,`Stabilizer8Part2.valid4,`Stabilizer8Part2.valid5,`Stabilizer8Part2.valid6,`Stabilizer8Part2.valid7,`Stabilizer8Part2.valid8,`Stabilizer8Part2.valid9,`Stabilizer8Part2.valid10,`Stabilizer8Part2.valid11,`Stabilizer8Part2.valid12,`Stabilizer8Part3.valid0,`Stabilizer8Part3.valid1,`Stabilizer8Part3.valid2,`Stabilizer8Part3.valid3,`Stabilizer8Part3.valid4,`Stabilizer8Part3.valid5,`Stabilizer8Part3.valid6,`Stabilizer8Part3.valid7,`Stabilizer8Part3.valid8,`Stabilizer8Part3.valid9,`Stabilizer8Part3.valid10,`Stabilizer8Part3.valid11,`Stabilizer8Part3.valid12,`Stabilizer8Part4.valid0,`Stabilizer8Part4.valid1,`Stabilizer8Part4.valid2,`Stabilizer8Part4.valid3,`Stabilizer8Part4.valid4,`Stabilizer8Part4.valid5,`Stabilizer8Part4.valid6,`Stabilizer8Part4.valid7,`Stabilizer8Part4.valid8,`Stabilizer8Part4.valid9,`Stabilizer8Part4.valid10,`Stabilizer8Part4.valid11,`Stabilizer8Part4.valid12,`Stabilizer8Part5.valid0,`Stabilizer8Part5.valid1]
#eval followsBody `Checks96.classification [`Checks96.nine,`Checks96.retained,`Mirror95.reduceNine,`Short96.transfer,`Stabilizer9.excluded,`Intervals86.excluded,`Window80.valid,`ContactOrder.fromCoverage,`ContactOrder.threeKits,`Poly.layouts504,`Stabilizer9Part0.valid0,`Stabilizer9Part0.valid1,`Stabilizer9Part0.valid2,`Stabilizer9Part0.valid3,`Stabilizer9Part0.valid4]
#check Canon92.permutation
#print axioms Canon92.permutation
#check Canon92.nameAt
#print axioms Canon92.nameAt
#check Canon92.rangeAt
#print axioms Canon92.rangeAt
#check Canon92.rangeName
#print axioms Canon92.rangeName
#check Canon92.neutral
#print axioms Canon92.neutral
#check Canon92.unpack
#print axioms Canon92.unpack
#check Canon92.mulPerm
#print axioms Canon92.mulPerm
#check Canon92.product
#print axioms Canon92.product
#check Canon92.mulGood
#print axioms Canon92.mulGood
#check Canon92.invPerm
#print axioms Canon92.invPerm
#check Canon92.inverse
#print axioms Canon92.inverse
#check Canon92.invGood
#print axioms Canon92.invGood
#check Canon92.Turn.refl
#print axioms Canon92.Turn.refl
#check Canon92.Turn.symm
#print axioms Canon92.Turn.symm
#check Canon92.Turn.trans
#print axioms Canon92.Turn.trans
#check Canon92.Turn.map
#print axioms Canon92.Turn.map
#check Canon92.legPair
#print axioms Canon92.legPair
#check Canon92.Turn.edgesPerm
#print axioms Canon92.Turn.edgesPerm
#check Canon92.legsMap
#print axioms Canon92.legsMap
#check Canon92.edgesMap
#print axioms Canon92.edgesMap
#check Canon92.best
#print axioms Canon92.best
#check Canon92.spinIff
#print axioms Canon92.spinIff
#check Canon92.turnSpin
#print axioms Canon92.turnSpin
#check Canon92.least
#print axioms Canon92.least
#check Canon92.spinEq
#print axioms Canon92.spinEq
#check Canon92.arranged
#print axioms Canon92.arranged
#check Canon92.sorted
#print axioms Canon92.sorted
#check Canon92.uniqueSort
#print axioms Canon92.uniqueSort
#check Canon92.sameForm
#print axioms Canon92.sameForm
#check Canon92.formCongr
#print axioms Canon92.formCongr
#check Canon92.formLength
#print axioms Canon92.formLength
#check Canon92.actTwice
#print axioms Canon92.actTwice
#check Canon92.twice
#print axioms Canon92.twice
#check Canon92.boundedForm
#print axioms Canon92.boundedForm
#check Canon92.picksComplete
#print axioms Canon92.picksComplete
#check Canon92.ordersIff
#print axioms Canon92.ordersIff
#check Canon92.witness
#print axioms Canon92.witness
#check Canon92.smaller
#print axioms Canon92.smaller
#check Canon92.compose
#print axioms Canon92.compose
#check Canon92.undo
#print axioms Canon92.undo
#check Canon92.invariant
#print axioms Canon92.invariant
#check Canon92.keyIff
#print axioms Canon92.keyIff
#check Canon92.preKey
#print axioms Canon92.preKey
#check Canon92.keySize
#print axioms Canon92.keySize
#check Slice91.extend
#print axioms Slice91.extend
#check Slice91.combine
#print axioms Slice91.combine
#check Slice91.source
#print axioms Slice91.source
#check Slice91.chunk
#print axioms Slice91.chunk
#check Slice91.nineEq
#print axioms Slice91.nineEq
#check Canon92.memCoalesce
#print axioms Canon92.memCoalesce
#check Canon92.strictCoalesce
#print axioms Canon92.strictCoalesce
#check Canon92.memCompact
#print axioms Canon92.memCompact
#check Canon92.nodupCompact
#print axioms Canon92.nodupCompact
#check Canon92.agrees
#print axioms Canon92.agrees
#check Canon92.nodup
#print axioms Canon92.nodup
#check Canon92.domainIff
#print axioms Canon92.domainIff
#check Canon92.inDomain
#print axioms Canon92.inDomain
#check Canon92.extensive
#print axioms Canon92.extensive
#check Canon92.keyBound
#print axioms Canon92.keyBound
#check Canon92.keyFixed
#print axioms Canon92.keyFixed
#check Canon92.indexed
#print axioms Canon92.indexed
#check Canon92.readKey
#print axioms Canon92.readKey
#check Canon92.chooseRight
#print axioms Canon92.chooseRight
#check Canon92.inCatalog
#print axioms Canon92.inCatalog
#check Canon92.noSubstitution
#print axioms Canon92.noSubstitution
#check Canon92.turnFits
#print axioms Canon92.turnFits
#check Canon92.assign
#print axioms Canon92.assign
#check Canon92.align
#print axioms Canon92.align
#check Canon92.inputBound
#print axioms Canon92.inputBound
#check Canon92.changeOrder
#print axioms Canon92.changeOrder
#check Canon92.actual
#print axioms Canon92.actual
#check Canon92.exhaustive
#print axioms Canon92.exhaustive
#check Canon92.exclude
#print axioms Canon92.exclude
#check Canon92.toLedger
#print axioms Canon92.toLedger
#check Canon92.nine
#print axioms Canon92.nine
#check Canon92.emptyRegistry
#print axioms Canon92.emptyRegistry
#check Canon92.emptyNine
#print axioms Canon92.emptyNine
#check Canon92.relabelFace
#print axioms Canon92.relabelFace
#check Canon92.peelBounds
#print axioms Canon92.peelBounds
#check Canon92.turnBounds
#print axioms Canon92.turnBounds
#check Canon92.reached
#print axioms Canon92.reached
#check Canon92.menuBounds
#print axioms Canon92.menuBounds
#check Canon92.selected
#print axioms Canon92.selected
#check Canon92.candidateBounds
#print axioms Canon92.candidateBounds
#check Canon92.sourceBounds
#print axioms Canon92.sourceBounds
#check Canon92.domainBounds
#print axioms Canon92.domainBounds
#check Canon92.specification
#print axioms Canon92.specification
#check Canon92.groupWords
#print axioms Canon92.groupWords
#check Canon92.groupSize
#print axioms Canon92.groupSize
#check Canon92.groupMember
#print axioms Canon92.groupMember
#check Canon92.exactlyOnce
#print axioms Canon92.exactlyOnce
#check Canon92.separate
#print axioms Canon92.separate
#check Canon92.complete
#print axioms Canon92.complete
#check Canon92.generated
#print axioms Canon92.generated
#check Balance93.unitsNodup
#print axioms Balance93.unitsNodup
#check Balance93.parameterize
#print axioms Balance93.parameterize
#check Balance93.unitIff
#print axioms Balance93.unitIff
#check Balance93.size
#print axioms Balance93.size
#check Balance93.reversePoint
#print axioms Balance93.reversePoint
#check Balance93.inside
#print axioms Balance93.inside
#check Balance93.seam
#print axioms Balance93.seam
#check Balance93.asPairs
#print axioms Balance93.asPairs
#check Balance93.shared
#print axioms Balance93.shared
#check Balance93.positive
#print axioms Balance93.positive
#check Balance93.charged
#print axioms Balance93.charged
#check Balance93.allShares
#print axioms Balance93.allShares
#check Balance93.limit
#print axioms Balance93.limit
#check Balance93.internal
#print axioms Balance93.internal
#check Balance93.factor
#print axioms Balance93.factor
#check Balance93.majorize
#print axioms Balance93.majorize
#check Balance93.reverseSum
#print axioms Balance93.reverseSum
#check Balance93.totalLE
#print axioms Balance93.totalLE
#check Balance93.paired
#print axioms Balance93.paired
#check Balance93.balance
#print axioms Balance93.balance
#check Balance93.eachZero
#print axioms Balance93.eachZero
#check Balance93.asLevel
#print axioms Balance93.asLevel
#check Balance93.opposite
#print axioms Balance93.opposite
#check Balance93.expand
#print axioms Balance93.expand
#check Balance93.translate
#print axioms Balance93.translate
#check Balance93.oppositeLevel
#print axioms Balance93.oppositeLevel
#check Balance93.inward
#print axioms Balance93.inward
#check Balance93.rigid
#print axioms Balance93.rigid
#check Balance93.identical
#print axioms Balance93.identical
#check Motion94.reflects
#print axioms Motion94.reflects
#check Motion94.reflectsCong
#print axioms Motion94.reflectsCong
#check Motion94.oneContact
#print axioms Motion94.oneContact
#check Motion94.captured
#print axioms Motion94.captured
#check Motion94.sameArea
#print axioms Motion94.sameArea
#check Motion94.compare
#print axioms Motion94.compare
#check Motion94.indexAt
#print axioms Motion94.indexAt
#check Motion94.preserves
#print axioms Motion94.preserves
#check Motion94.noMotion
#print axioms Motion94.noMotion
#check Motion94.checked
#print axioms Motion94.checked
#check Motion94.retrieved
#print axioms Motion94.retrieved
#check Mirror95.twice
#print axioms Mirror95.twice
#check Mirror95.inj
#print axioms Mirror95.inj
#check Mirror95.deep
#print axioms Mirror95.deep
#check Mirror95.touched
#print axioms Mirror95.touched
#check Mirror95.inner
#print axioms Mirror95.inner
#check Mirror95.rimCount
#print axioms Mirror95.rimCount
#check Mirror95.reflect
#print axioms Mirror95.reflect
#check Mirror95.follows
#print axioms Mirror95.follows
#check Mirror95.next
#print axioms Mirror95.next
#check Mirror95.permBy
#print axioms Mirror95.permBy
#check Mirror95.mapOnce
#print axioms Mirror95.mapOnce
#check Mirror95.pairedCell
#print axioms Mirror95.pairedCell
#check Mirror95.reflectedCut
#print axioms Mirror95.reflectedCut
#check Mirror95.threeIff
#print axioms Mirror95.threeIff
#check Mirror95.nodeIff
#print axioms Mirror95.nodeIff
#check Mirror95.sites
#print axioms Mirror95.sites
#check Mirror95.idTwice
#print axioms Mirror95.idTwice
#check Mirror95.idInj
#print axioms Mirror95.idInj
#check Mirror95.ext
#print axioms Mirror95.ext
#check Mirror95.below
#print axioms Mirror95.below
#check Mirror95.backward
#print axioms Mirror95.backward
#check Mirror95.ordering
#print axioms Mirror95.ordering
#check Mirror95.atIndex
#print axioms Mirror95.atIndex
#check Mirror95.pairsLast
#print axioms Mirror95.pairsLast
#check Mirror95.pairsRev
#print axioms Mirror95.pairsRev
#check Mirror95.adjacent
#print axioms Mirror95.adjacent
#check Mirror95.member
#print axioms Mirror95.member
#check Mirror95.arc
#print axioms Mirror95.arc
#check Mirror95.atSite
#print axioms Mirror95.atSite
#check Mirror95.rowMap
#print axioms Mirror95.rowMap
#check Mirror95.mark
#print axioms Mirror95.mark
#check Atlas91.G74.enumerated
#print axioms Atlas91.G74.enumerated
#check Atlas91.G74.size
#print axioms Atlas91.G74.size
#check Atlas91.G74.ok0
#print axioms Atlas91.G74.ok0
#check Atlas91.G74.batch0
#print axioms Atlas91.G74.batch0
#check Atlas91.G74.covers
#print axioms Atlas91.G74.covers
#check Atlas91.G75.enumerated
#print axioms Atlas91.G75.enumerated
#check Atlas91.G75.size
#print axioms Atlas91.G75.size
#check Atlas91.G75.ok0
#print axioms Atlas91.G75.ok0
#check Atlas91.G75.batch0
#print axioms Atlas91.G75.batch0
#check Atlas91.G75.covers
#print axioms Atlas91.G75.covers
#check Atlas91.G76.enumerated
#print axioms Atlas91.G76.enumerated
#check Atlas91.G76.size
#print axioms Atlas91.G76.size
#check Atlas91.G76.ok0
#print axioms Atlas91.G76.ok0
#check Atlas91.G76.batch0
#print axioms Atlas91.G76.batch0
#check Atlas91.G76.ok1
#print axioms Atlas91.G76.ok1
#check Atlas91.G76.batch1
#print axioms Atlas91.G76.batch1
#check Atlas91.G76.ok2
#print axioms Atlas91.G76.ok2
#check Atlas91.G76.batch2
#print axioms Atlas91.G76.batch2
#check Atlas91.G76.covers
#print axioms Atlas91.G76.covers
#check Atlas91.G77.enumerated
#print axioms Atlas91.G77.enumerated
#check Atlas91.G77.size
#print axioms Atlas91.G77.size
#check Atlas91.G77.ok0
#print axioms Atlas91.G77.ok0
#check Atlas91.G77.batch0
#print axioms Atlas91.G77.batch0
#check Atlas91.G77.ok1
#print axioms Atlas91.G77.ok1
#check Atlas91.G77.batch1
#print axioms Atlas91.G77.batch1
#check Atlas91.G77.ok2
#print axioms Atlas91.G77.ok2
#check Atlas91.G77.batch2
#print axioms Atlas91.G77.batch2
#check Atlas91.G77.ok3
#print axioms Atlas91.G77.ok3
#check Atlas91.G77.batch3
#print axioms Atlas91.G77.batch3
#check Atlas91.G77.ok4
#print axioms Atlas91.G77.ok4
#check Atlas91.G77.batch4
#print axioms Atlas91.G77.batch4
#check Atlas91.G77.ok5
#print axioms Atlas91.G77.ok5
#check Atlas91.G77.batch5
#print axioms Atlas91.G77.batch5
#check Atlas91.G77.covers
#print axioms Atlas91.G77.covers
#check Atlas91.sizeSeven
#print axioms Atlas91.sizeSeven
#check Atlas91.coversSeven
#print axioms Atlas91.coversSeven
#check Atlas91.actualSeven
#print axioms Atlas91.actualSeven
#check Atlas91.excludeSeven
#print axioms Atlas91.excludeSeven
#check Atlas91.G84.enumerated
#print axioms Atlas91.G84.enumerated
#check Atlas91.G84.size
#print axioms Atlas91.G84.size
#check Atlas91.G84.step0_0C
#print axioms Atlas91.G84.step0_0C
#check Atlas91.G84.step0_0
#print axioms Atlas91.G84.step0_0
#check Atlas91.G84.step0_1C
#print axioms Atlas91.G84.step0_1C
#check Atlas91.G84.step0_1
#print axioms Atlas91.G84.step0_1
#check Atlas91.G84.step0_2C
#print axioms Atlas91.G84.step0_2C
#check Atlas91.G84.step0_2
#print axioms Atlas91.G84.step0_2
#check Atlas91.G84.step0_3C
#print axioms Atlas91.G84.step0_3C
#check Atlas91.G84.step0_3
#print axioms Atlas91.G84.step0_3
#check Atlas91.G84.step0_4C
#print axioms Atlas91.G84.step0_4C
#check Atlas91.G84.step0_4
#print axioms Atlas91.G84.step0_4
#check Atlas91.G84.step0_5C
#print axioms Atlas91.G84.step0_5C
#check Atlas91.G84.step0_5
#print axioms Atlas91.G84.step0_5
#check Atlas91.G84.batch0
#print axioms Atlas91.G84.batch0
#check Atlas91.G84.step1_0C
#print axioms Atlas91.G84.step1_0C
#check Atlas91.G84.step1_0
#print axioms Atlas91.G84.step1_0
#check Atlas91.G84.step1_1C
#print axioms Atlas91.G84.step1_1C
#check Atlas91.G84.step1_1
#print axioms Atlas91.G84.step1_1
#check Atlas91.G84.batch1
#print axioms Atlas91.G84.batch1
#check Atlas91.G84.step2_0C
#print axioms Atlas91.G84.step2_0C
#check Atlas91.G84.step2_0
#print axioms Atlas91.G84.step2_0
#check Atlas91.G84.step2_1C
#print axioms Atlas91.G84.step2_1C
#check Atlas91.G84.step2_1
#print axioms Atlas91.G84.step2_1
#check Atlas91.G84.step2_2C
#print axioms Atlas91.G84.step2_2C
#check Atlas91.G84.step2_2
#print axioms Atlas91.G84.step2_2
#check Atlas91.G84.step2_3C
#print axioms Atlas91.G84.step2_3C
#check Atlas91.G84.step2_3
#print axioms Atlas91.G84.step2_3
#check Atlas91.G84.batch2
#print axioms Atlas91.G84.batch2
#check Atlas91.G84.step3_0C
#print axioms Atlas91.G84.step3_0C
#check Atlas91.G84.step3_0
#print axioms Atlas91.G84.step3_0
#check Atlas91.G84.step3_1C
#print axioms Atlas91.G84.step3_1C
#check Atlas91.G84.step3_1
#print axioms Atlas91.G84.step3_1
#check Atlas91.G84.step3_2C
#print axioms Atlas91.G84.step3_2C
#check Atlas91.G84.step3_2
#print axioms Atlas91.G84.step3_2
#check Atlas91.G84.step3_3C
#print axioms Atlas91.G84.step3_3C
#check Atlas91.G84.step3_3
#print axioms Atlas91.G84.step3_3
#check Atlas91.G84.step3_4C
#print axioms Atlas91.G84.step3_4C
#check Atlas91.G84.step3_4
#print axioms Atlas91.G84.step3_4
#check Atlas91.G84.batch3
#print axioms Atlas91.G84.batch3
#check Atlas91.G84.step4_0C
#print axioms Atlas91.G84.step4_0C
#check Atlas91.G84.step4_0
#print axioms Atlas91.G84.step4_0
#check Atlas91.G84.step4_1C
#print axioms Atlas91.G84.step4_1C
#check Atlas91.G84.step4_1
#print axioms Atlas91.G84.step4_1
#check Atlas91.G84.step4_2C
#print axioms Atlas91.G84.step4_2C
#check Atlas91.G84.step4_2
#print axioms Atlas91.G84.step4_2
#check Atlas91.G84.step4_3C
#print axioms Atlas91.G84.step4_3C
#check Atlas91.G84.step4_3
#print axioms Atlas91.G84.step4_3
#check Atlas91.G84.batch4
#print axioms Atlas91.G84.batch4
#check Atlas91.G84.step5_0C
#print axioms Atlas91.G84.step5_0C
#check Atlas91.G84.step5_0
#print axioms Atlas91.G84.step5_0
#check Atlas91.G84.step5_1C
#print axioms Atlas91.G84.step5_1C
#check Atlas91.G84.step5_1
#print axioms Atlas91.G84.step5_1
#check Atlas91.G84.step5_2C
#print axioms Atlas91.G84.step5_2C
#check Atlas91.G84.step5_2
#print axioms Atlas91.G84.step5_2
#check Atlas91.G84.batch5
#print axioms Atlas91.G84.batch5
#check Atlas91.G84.step6_0C
#print axioms Atlas91.G84.step6_0C
#check Atlas91.G84.step6_0
#print axioms Atlas91.G84.step6_0
#check Atlas91.G84.step6_1C
#print axioms Atlas91.G84.step6_1C
#check Atlas91.G84.step6_1
#print axioms Atlas91.G84.step6_1
#check Atlas91.G84.step6_2C
#print axioms Atlas91.G84.step6_2C
#check Atlas91.G84.step6_2
#print axioms Atlas91.G84.step6_2
#check Atlas91.G84.step6_3C
#print axioms Atlas91.G84.step6_3C
#check Atlas91.G84.step6_3
#print axioms Atlas91.G84.step6_3
#check Atlas91.G84.step6_4C
#print axioms Atlas91.G84.step6_4C
#check Atlas91.G84.step6_4
#print axioms Atlas91.G84.step6_4
#check Atlas91.G84.batch6
#print axioms Atlas91.G84.batch6
#check Atlas91.G84.step7_0C
#print axioms Atlas91.G84.step7_0C
#check Atlas91.G84.step7_0
#print axioms Atlas91.G84.step7_0
#check Atlas91.G84.step7_1C
#print axioms Atlas91.G84.step7_1C
#check Atlas91.G84.step7_1
#print axioms Atlas91.G84.step7_1
#check Atlas91.G84.step7_2C
#print axioms Atlas91.G84.step7_2C
#check Atlas91.G84.step7_2
#print axioms Atlas91.G84.step7_2
#check Atlas91.G84.batch7
#print axioms Atlas91.G84.batch7
#check Atlas91.G84.step8_0C
#print axioms Atlas91.G84.step8_0C
#check Atlas91.G84.step8_0
#print axioms Atlas91.G84.step8_0
#check Atlas91.G84.step8_1C
#print axioms Atlas91.G84.step8_1C
#check Atlas91.G84.step8_1
#print axioms Atlas91.G84.step8_1
#check Atlas91.G84.step8_2C
#print axioms Atlas91.G84.step8_2C
#check Atlas91.G84.step8_2
#print axioms Atlas91.G84.step8_2
#check Atlas91.G84.batch8
#print axioms Atlas91.G84.batch8
#check Atlas91.G84.step9_0C
#print axioms Atlas91.G84.step9_0C
#check Atlas91.G84.step9_0
#print axioms Atlas91.G84.step9_0
#check Atlas91.G84.step9_1C
#print axioms Atlas91.G84.step9_1C
#check Atlas91.G84.step9_1
#print axioms Atlas91.G84.step9_1
#check Atlas91.G84.step9_2C
#print axioms Atlas91.G84.step9_2C
#check Atlas91.G84.step9_2
#print axioms Atlas91.G84.step9_2
#check Atlas91.G84.step9_3C
#print axioms Atlas91.G84.step9_3C
#check Atlas91.G84.step9_3
#print axioms Atlas91.G84.step9_3
#check Atlas91.G84.batch9
#print axioms Atlas91.G84.batch9
#check Atlas91.G84.step10_0C
#print axioms Atlas91.G84.step10_0C
#check Atlas91.G84.step10_0
#print axioms Atlas91.G84.step10_0
#check Atlas91.G84.step10_1C
#print axioms Atlas91.G84.step10_1C
#check Atlas91.G84.step10_1
#print axioms Atlas91.G84.step10_1
#check Atlas91.G84.step10_2C
#print axioms Atlas91.G84.step10_2C
#check Atlas91.G84.step10_2
#print axioms Atlas91.G84.step10_2
#check Atlas91.G84.step10_3C
#print axioms Atlas91.G84.step10_3C
#check Atlas91.G84.step10_3
#print axioms Atlas91.G84.step10_3
#check Atlas91.G84.step10_4C
#print axioms Atlas91.G84.step10_4C
#check Atlas91.G84.step10_4
#print axioms Atlas91.G84.step10_4
#check Atlas91.G84.step10_5C
#print axioms Atlas91.G84.step10_5C
#check Atlas91.G84.step10_5
#print axioms Atlas91.G84.step10_5
#check Atlas91.G84.batch10
#print axioms Atlas91.G84.batch10
#check Atlas91.G84.step11_0C
#print axioms Atlas91.G84.step11_0C
#check Atlas91.G84.step11_0
#print axioms Atlas91.G84.step11_0
#check Atlas91.G84.step11_1C
#print axioms Atlas91.G84.step11_1C
#check Atlas91.G84.step11_1
#print axioms Atlas91.G84.step11_1
#check Atlas91.G84.step11_2C
#print axioms Atlas91.G84.step11_2C
#check Atlas91.G84.step11_2
#print axioms Atlas91.G84.step11_2
#check Atlas91.G84.step11_3C
#print axioms Atlas91.G84.step11_3C
#check Atlas91.G84.step11_3
#print axioms Atlas91.G84.step11_3
#check Atlas91.G84.step11_4C
#print axioms Atlas91.G84.step11_4C
#check Atlas91.G84.step11_4
#print axioms Atlas91.G84.step11_4
#check Atlas91.G84.batch11
#print axioms Atlas91.G84.batch11
#check Atlas91.G84.covers
#print axioms Atlas91.G84.covers
#check Atlas91.G85.enumerated
#print axioms Atlas91.G85.enumerated
#check Atlas91.G85.size
#print axioms Atlas91.G85.size
#check Atlas91.G85.step0_0C
#print axioms Atlas91.G85.step0_0C
#check Atlas91.G85.step0_0
#print axioms Atlas91.G85.step0_0
#check Atlas91.G85.step0_1C
#print axioms Atlas91.G85.step0_1C
#check Atlas91.G85.step0_1
#print axioms Atlas91.G85.step0_1
#check Atlas91.G85.step0_2C
#print axioms Atlas91.G85.step0_2C
#check Atlas91.G85.step0_2
#print axioms Atlas91.G85.step0_2
#check Atlas91.G85.step0_3C
#print axioms Atlas91.G85.step0_3C
#check Atlas91.G85.step0_3
#print axioms Atlas91.G85.step0_3
#check Atlas91.G85.step0_4C
#print axioms Atlas91.G85.step0_4C
#check Atlas91.G85.step0_4
#print axioms Atlas91.G85.step0_4
#check Atlas91.G85.step0_5C
#print axioms Atlas91.G85.step0_5C
#check Atlas91.G85.step0_5
#print axioms Atlas91.G85.step0_5
#check Atlas91.G85.step0_6C
#print axioms Atlas91.G85.step0_6C
#check Atlas91.G85.step0_6
#print axioms Atlas91.G85.step0_6
#check Atlas91.G85.step0_7C
#print axioms Atlas91.G85.step0_7C
#check Atlas91.G85.step0_7
#print axioms Atlas91.G85.step0_7
#check Atlas91.G85.step0_8C
#print axioms Atlas91.G85.step0_8C
#check Atlas91.G85.step0_8
#print axioms Atlas91.G85.step0_8
#check Atlas91.G85.batch0
#print axioms Atlas91.G85.batch0
#check Atlas91.G85.step1_0C
#print axioms Atlas91.G85.step1_0C
#check Atlas91.G85.step1_0
#print axioms Atlas91.G85.step1_0
#check Atlas91.G85.step1_1C
#print axioms Atlas91.G85.step1_1C
#check Atlas91.G85.step1_1
#print axioms Atlas91.G85.step1_1
#check Atlas91.G85.step1_2C
#print axioms Atlas91.G85.step1_2C
#check Atlas91.G85.step1_2
#print axioms Atlas91.G85.step1_2
#check Atlas91.G85.step1_3C
#print axioms Atlas91.G85.step1_3C
#check Atlas91.G85.step1_3
#print axioms Atlas91.G85.step1_3
#check Atlas91.G85.step1_4C
#print axioms Atlas91.G85.step1_4C
#check Atlas91.G85.step1_4
#print axioms Atlas91.G85.step1_4
#check Atlas91.G85.step1_5C
#print axioms Atlas91.G85.step1_5C
#check Atlas91.G85.step1_5
#print axioms Atlas91.G85.step1_5
#check Atlas91.G85.step1_6C
#print axioms Atlas91.G85.step1_6C
#check Atlas91.G85.step1_6
#print axioms Atlas91.G85.step1_6
#check Atlas91.G85.batch1
#print axioms Atlas91.G85.batch1
#check Atlas91.G85.step2_0C
#print axioms Atlas91.G85.step2_0C
#check Atlas91.G85.step2_0
#print axioms Atlas91.G85.step2_0
#check Atlas91.G85.step2_1C
#print axioms Atlas91.G85.step2_1C
#check Atlas91.G85.step2_1
#print axioms Atlas91.G85.step2_1
#check Atlas91.G85.step2_2C
#print axioms Atlas91.G85.step2_2C
#check Atlas91.G85.step2_2
#print axioms Atlas91.G85.step2_2
#check Atlas91.G85.batch2
#print axioms Atlas91.G85.batch2
#check Atlas91.G85.step3_0C
#print axioms Atlas91.G85.step3_0C
#check Atlas91.G85.step3_0
#print axioms Atlas91.G85.step3_0
#check Atlas91.G85.step3_1C
#print axioms Atlas91.G85.step3_1C
#check Atlas91.G85.step3_1
#print axioms Atlas91.G85.step3_1
#check Atlas91.G85.step3_2C
#print axioms Atlas91.G85.step3_2C
#check Atlas91.G85.step3_2
#print axioms Atlas91.G85.step3_2
#check Atlas91.G85.step3_3C
#print axioms Atlas91.G85.step3_3C
#check Atlas91.G85.step3_3
#print axioms Atlas91.G85.step3_3
#check Atlas91.G85.step3_4C
#print axioms Atlas91.G85.step3_4C
#check Atlas91.G85.step3_4
#print axioms Atlas91.G85.step3_4
#check Atlas91.G85.step3_5C
#print axioms Atlas91.G85.step3_5C
#check Atlas91.G85.step3_5
#print axioms Atlas91.G85.step3_5
#check Atlas91.G85.step3_6C
#print axioms Atlas91.G85.step3_6C
#check Atlas91.G85.step3_6
#print axioms Atlas91.G85.step3_6
#check Atlas91.G85.step3_7C
#print axioms Atlas91.G85.step3_7C
#check Atlas91.G85.step3_7
#print axioms Atlas91.G85.step3_7
#check Atlas91.G85.batch3
#print axioms Atlas91.G85.batch3
#check Atlas91.G85.step4_0C
#print axioms Atlas91.G85.step4_0C
#check Atlas91.G85.step4_0
#print axioms Atlas91.G85.step4_0
#check Atlas91.G85.step4_1C
#print axioms Atlas91.G85.step4_1C
#check Atlas91.G85.step4_1
#print axioms Atlas91.G85.step4_1
#check Atlas91.G85.step4_2C
#print axioms Atlas91.G85.step4_2C
#check Atlas91.G85.step4_2
#print axioms Atlas91.G85.step4_2
#check Atlas91.G85.step4_3C
#print axioms Atlas91.G85.step4_3C
#check Atlas91.G85.step4_3
#print axioms Atlas91.G85.step4_3
#check Atlas91.G85.step4_4C
#print axioms Atlas91.G85.step4_4C
#check Atlas91.G85.step4_4
#print axioms Atlas91.G85.step4_4
#check Atlas91.G85.step4_5C
#print axioms Atlas91.G85.step4_5C
#check Atlas91.G85.step4_5
#print axioms Atlas91.G85.step4_5
#check Atlas91.G85.step4_6C
#print axioms Atlas91.G85.step4_6C
#check Atlas91.G85.step4_6
#print axioms Atlas91.G85.step4_6
#check Atlas91.G85.step4_7C
#print axioms Atlas91.G85.step4_7C
#check Atlas91.G85.step4_7
#print axioms Atlas91.G85.step4_7
#check Atlas91.G85.step4_8C
#print axioms Atlas91.G85.step4_8C
#check Atlas91.G85.step4_8
#print axioms Atlas91.G85.step4_8
#check Atlas91.G85.batch4
#print axioms Atlas91.G85.batch4
#check Atlas91.G85.step5_0C
#print axioms Atlas91.G85.step5_0C
#check Atlas91.G85.step5_0
#print axioms Atlas91.G85.step5_0
#check Atlas91.G85.step5_1C
#print axioms Atlas91.G85.step5_1C
#check Atlas91.G85.step5_1
#print axioms Atlas91.G85.step5_1
#check Atlas91.G85.step5_2C
#print axioms Atlas91.G85.step5_2C
#check Atlas91.G85.step5_2
#print axioms Atlas91.G85.step5_2
#check Atlas91.G85.step5_3C
#print axioms Atlas91.G85.step5_3C
#check Atlas91.G85.step5_3
#print axioms Atlas91.G85.step5_3
#check Atlas91.G85.batch5
#print axioms Atlas91.G85.batch5
#check Atlas91.G85.step6_0C
#print axioms Atlas91.G85.step6_0C
#check Atlas91.G85.step6_0
#print axioms Atlas91.G85.step6_0
#check Atlas91.G85.step6_1C
#print axioms Atlas91.G85.step6_1C
#check Atlas91.G85.step6_1
#print axioms Atlas91.G85.step6_1
#check Atlas91.G85.step6_2C
#print axioms Atlas91.G85.step6_2C
#check Atlas91.G85.step6_2
#print axioms Atlas91.G85.step6_2
#check Atlas91.G85.step6_3C
#print axioms Atlas91.G85.step6_3C
#check Atlas91.G85.step6_3
#print axioms Atlas91.G85.step6_3
#check Atlas91.G85.step6_4C
#print axioms Atlas91.G85.step6_4C
#check Atlas91.G85.step6_4
#print axioms Atlas91.G85.step6_4
#check Atlas91.G85.step6_5C
#print axioms Atlas91.G85.step6_5C
#check Atlas91.G85.step6_5
#print axioms Atlas91.G85.step6_5
#check Atlas91.G85.step6_6C
#print axioms Atlas91.G85.step6_6C
#check Atlas91.G85.step6_6
#print axioms Atlas91.G85.step6_6
#check Atlas91.G85.step6_7C
#print axioms Atlas91.G85.step6_7C
#check Atlas91.G85.step6_7
#print axioms Atlas91.G85.step6_7
#check Atlas91.G85.step6_8C
#print axioms Atlas91.G85.step6_8C
#check Atlas91.G85.step6_8
#print axioms Atlas91.G85.step6_8
#check Atlas91.G85.batch6
#print axioms Atlas91.G85.batch6
#check Atlas91.G85.step7_0C
#print axioms Atlas91.G85.step7_0C
#check Atlas91.G85.step7_0
#print axioms Atlas91.G85.step7_0
#check Atlas91.G85.step7_1C
#print axioms Atlas91.G85.step7_1C
#check Atlas91.G85.step7_1
#print axioms Atlas91.G85.step7_1
#check Atlas91.G85.step7_2C
#print axioms Atlas91.G85.step7_2C
#check Atlas91.G85.step7_2
#print axioms Atlas91.G85.step7_2
#check Atlas91.G85.step7_3C
#print axioms Atlas91.G85.step7_3C
#check Atlas91.G85.step7_3
#print axioms Atlas91.G85.step7_3
#check Atlas91.G85.step7_4C
#print axioms Atlas91.G85.step7_4C
#check Atlas91.G85.step7_4
#print axioms Atlas91.G85.step7_4
#check Atlas91.G85.step7_5C
#print axioms Atlas91.G85.step7_5C
#check Atlas91.G85.step7_5
#print axioms Atlas91.G85.step7_5
#check Atlas91.G85.step7_6C
#print axioms Atlas91.G85.step7_6C
#check Atlas91.G85.step7_6
#print axioms Atlas91.G85.step7_6
#check Atlas91.G85.step7_7C
#print axioms Atlas91.G85.step7_7C
#check Atlas91.G85.step7_7
#print axioms Atlas91.G85.step7_7
#check Atlas91.G85.step7_8C
#print axioms Atlas91.G85.step7_8C
#check Atlas91.G85.step7_8
#print axioms Atlas91.G85.step7_8
#check Atlas91.G85.step7_9C
#print axioms Atlas91.G85.step7_9C
#check Atlas91.G85.step7_9
#print axioms Atlas91.G85.step7_9
#check Atlas91.G85.step7_10C
#print axioms Atlas91.G85.step7_10C
#check Atlas91.G85.step7_10
#print axioms Atlas91.G85.step7_10
#check Atlas91.G85.step7_11C
#print axioms Atlas91.G85.step7_11C
#check Atlas91.G85.step7_11
#print axioms Atlas91.G85.step7_11
#check Atlas91.G85.batch7
#print axioms Atlas91.G85.batch7
#check Atlas91.G85.step8_0C
#print axioms Atlas91.G85.step8_0C
#check Atlas91.G85.step8_0
#print axioms Atlas91.G85.step8_0
#check Atlas91.G85.step8_1C
#print axioms Atlas91.G85.step8_1C
#check Atlas91.G85.step8_1
#print axioms Atlas91.G85.step8_1
#check Atlas91.G85.step8_2C
#print axioms Atlas91.G85.step8_2C
#check Atlas91.G85.step8_2
#print axioms Atlas91.G85.step8_2
#check Atlas91.G85.step8_3C
#print axioms Atlas91.G85.step8_3C
#check Atlas91.G85.step8_3
#print axioms Atlas91.G85.step8_3
#check Atlas91.G85.batch8
#print axioms Atlas91.G85.batch8
#check Atlas91.G85.covers
#print axioms Atlas91.G85.covers
#check Atlas91.G86.enumerated
#print axioms Atlas91.G86.enumerated
#check Atlas91.G86.size
#print axioms Atlas91.G86.size
#check Atlas91.G86.step0_0C
#print axioms Atlas91.G86.step0_0C
#check Atlas91.G86.step0_0
#print axioms Atlas91.G86.step0_0
#check Atlas91.G86.step0_1C
#print axioms Atlas91.G86.step0_1C
#check Atlas91.G86.step0_1
#print axioms Atlas91.G86.step0_1
#check Atlas91.G86.batch0
#print axioms Atlas91.G86.batch0
#check Atlas91.G86.step1_0C
#print axioms Atlas91.G86.step1_0C
#check Atlas91.G86.step1_0
#print axioms Atlas91.G86.step1_0
#check Atlas91.G86.step1_1C
#print axioms Atlas91.G86.step1_1C
#check Atlas91.G86.step1_1
#print axioms Atlas91.G86.step1_1
#check Atlas91.G86.step1_2C
#print axioms Atlas91.G86.step1_2C
#check Atlas91.G86.step1_2
#print axioms Atlas91.G86.step1_2
#check Atlas91.G86.step1_3C
#print axioms Atlas91.G86.step1_3C
#check Atlas91.G86.step1_3
#print axioms Atlas91.G86.step1_3
#check Atlas91.G86.batch1
#print axioms Atlas91.G86.batch1
#check Atlas91.G86.step2_0C
#print axioms Atlas91.G86.step2_0C
#check Atlas91.G86.step2_0
#print axioms Atlas91.G86.step2_0
#check Atlas91.G86.step2_1C
#print axioms Atlas91.G86.step2_1C
#check Atlas91.G86.step2_1
#print axioms Atlas91.G86.step2_1
#check Atlas91.G86.step2_2C
#print axioms Atlas91.G86.step2_2C
#check Atlas91.G86.step2_2
#print axioms Atlas91.G86.step2_2
#check Atlas91.G86.step2_3C
#print axioms Atlas91.G86.step2_3C
#check Atlas91.G86.step2_3
#print axioms Atlas91.G86.step2_3
#check Atlas91.G86.step2_4C
#print axioms Atlas91.G86.step2_4C
#check Atlas91.G86.step2_4
#print axioms Atlas91.G86.step2_4
#check Atlas91.G86.step2_5C
#print axioms Atlas91.G86.step2_5C
#check Atlas91.G86.step2_5
#print axioms Atlas91.G86.step2_5
#check Atlas91.G86.step2_6C
#print axioms Atlas91.G86.step2_6C
#check Atlas91.G86.step2_6
#print axioms Atlas91.G86.step2_6
#check Atlas91.G86.step2_7C
#print axioms Atlas91.G86.step2_7C
#check Atlas91.G86.step2_7
#print axioms Atlas91.G86.step2_7
#check Atlas91.G86.batch2
#print axioms Atlas91.G86.batch2
#check Atlas91.G86.step3_0C
#print axioms Atlas91.G86.step3_0C
#check Atlas91.G86.step3_0
#print axioms Atlas91.G86.step3_0
#check Atlas91.G86.step3_1C
#print axioms Atlas91.G86.step3_1C
#check Atlas91.G86.step3_1
#print axioms Atlas91.G86.step3_1
#check Atlas91.G86.step3_2C
#print axioms Atlas91.G86.step3_2C
#check Atlas91.G86.step3_2
#print axioms Atlas91.G86.step3_2
#check Atlas91.G86.step3_3C
#print axioms Atlas91.G86.step3_3C
#check Atlas91.G86.step3_3
#print axioms Atlas91.G86.step3_3
#check Atlas91.G86.step3_4C
#print axioms Atlas91.G86.step3_4C
#check Atlas91.G86.step3_4
#print axioms Atlas91.G86.step3_4
#check Atlas91.G86.step3_5C
#print axioms Atlas91.G86.step3_5C
#check Atlas91.G86.step3_5
#print axioms Atlas91.G86.step3_5
#check Atlas91.G86.step3_6C
#print axioms Atlas91.G86.step3_6C
#check Atlas91.G86.step3_6
#print axioms Atlas91.G86.step3_6
#check Atlas91.G86.batch3
#print axioms Atlas91.G86.batch3
#check Atlas91.G86.step4_0C
#print axioms Atlas91.G86.step4_0C
#check Atlas91.G86.step4_0
#print axioms Atlas91.G86.step4_0
#check Atlas91.G86.step4_1C
#print axioms Atlas91.G86.step4_1C
#check Atlas91.G86.step4_1
#print axioms Atlas91.G86.step4_1
#check Atlas91.G86.batch4
#print axioms Atlas91.G86.batch4
#check Atlas91.G86.step5_0C
#print axioms Atlas91.G86.step5_0C
#check Atlas91.G86.step5_0
#print axioms Atlas91.G86.step5_0
#check Atlas91.G86.step5_1C
#print axioms Atlas91.G86.step5_1C
#check Atlas91.G86.step5_1
#print axioms Atlas91.G86.step5_1
#check Atlas91.G86.step5_2C
#print axioms Atlas91.G86.step5_2C
#check Atlas91.G86.step5_2
#print axioms Atlas91.G86.step5_2
#check Atlas91.G86.step5_3C
#print axioms Atlas91.G86.step5_3C
#check Atlas91.G86.step5_3
#print axioms Atlas91.G86.step5_3
#check Atlas91.G86.step5_4C
#print axioms Atlas91.G86.step5_4C
#check Atlas91.G86.step5_4
#print axioms Atlas91.G86.step5_4
#check Atlas91.G86.step5_5C
#print axioms Atlas91.G86.step5_5C
#check Atlas91.G86.step5_5
#print axioms Atlas91.G86.step5_5
#check Atlas91.G86.batch5
#print axioms Atlas91.G86.batch5
#check Atlas91.G86.step6_0C
#print axioms Atlas91.G86.step6_0C
#check Atlas91.G86.step6_0
#print axioms Atlas91.G86.step6_0
#check Atlas91.G86.step6_1C
#print axioms Atlas91.G86.step6_1C
#check Atlas91.G86.step6_1
#print axioms Atlas91.G86.step6_1
#check Atlas91.G86.step6_2C
#print axioms Atlas91.G86.step6_2C
#check Atlas91.G86.step6_2
#print axioms Atlas91.G86.step6_2
#check Atlas91.G86.step6_3C
#print axioms Atlas91.G86.step6_3C
#check Atlas91.G86.step6_3
#print axioms Atlas91.G86.step6_3
#check Atlas91.G86.step6_4C
#print axioms Atlas91.G86.step6_4C
#check Atlas91.G86.step6_4
#print axioms Atlas91.G86.step6_4
#check Atlas91.G86.batch6
#print axioms Atlas91.G86.batch6
#check Atlas91.G86.step7_0C
#print axioms Atlas91.G86.step7_0C
#check Atlas91.G86.step7_0
#print axioms Atlas91.G86.step7_0
#check Atlas91.G86.step7_1C
#print axioms Atlas91.G86.step7_1C
#check Atlas91.G86.step7_1
#print axioms Atlas91.G86.step7_1
#check Atlas91.G86.batch7
#print axioms Atlas91.G86.batch7
#check Atlas91.G86.step8_0C
#print axioms Atlas91.G86.step8_0C
#check Atlas91.G86.step8_0
#print axioms Atlas91.G86.step8_0
#check Atlas91.G86.step8_1C
#print axioms Atlas91.G86.step8_1C
#check Atlas91.G86.step8_1
#print axioms Atlas91.G86.step8_1
#check Atlas91.G86.step8_2C
#print axioms Atlas91.G86.step8_2C
#check Atlas91.G86.step8_2
#print axioms Atlas91.G86.step8_2
#check Atlas91.G86.step8_3C
#print axioms Atlas91.G86.step8_3C
#check Atlas91.G86.step8_3
#print axioms Atlas91.G86.step8_3
#check Atlas91.G86.step8_4C
#print axioms Atlas91.G86.step8_4C
#check Atlas91.G86.step8_4
#print axioms Atlas91.G86.step8_4
#check Atlas91.G86.step8_5C
#print axioms Atlas91.G86.step8_5C
#check Atlas91.G86.step8_5
#print axioms Atlas91.G86.step8_5
#check Atlas91.G86.batch8
#print axioms Atlas91.G86.batch8
#check Atlas91.G86.step9_0C
#print axioms Atlas91.G86.step9_0C
#check Atlas91.G86.step9_0
#print axioms Atlas91.G86.step9_0
#check Atlas91.G86.step9_1C
#print axioms Atlas91.G86.step9_1C
#check Atlas91.G86.step9_1
#print axioms Atlas91.G86.step9_1
#check Atlas91.G86.step9_2C
#print axioms Atlas91.G86.step9_2C
#check Atlas91.G86.step9_2
#print axioms Atlas91.G86.step9_2
#check Atlas91.G86.step9_3C
#print axioms Atlas91.G86.step9_3C
#check Atlas91.G86.step9_3
#print axioms Atlas91.G86.step9_3
#check Atlas91.G86.step9_4C
#print axioms Atlas91.G86.step9_4C
#check Atlas91.G86.step9_4
#print axioms Atlas91.G86.step9_4
#check Atlas91.G86.step9_5C
#print axioms Atlas91.G86.step9_5C
#check Atlas91.G86.step9_5
#print axioms Atlas91.G86.step9_5
#check Atlas91.G86.step9_6C
#print axioms Atlas91.G86.step9_6C
#check Atlas91.G86.step9_6
#print axioms Atlas91.G86.step9_6
#check Atlas91.G86.step9_7C
#print axioms Atlas91.G86.step9_7C
#check Atlas91.G86.step9_7
#print axioms Atlas91.G86.step9_7
#check Atlas91.G86.batch9
#print axioms Atlas91.G86.batch9
#check Atlas91.G86.step10_0C
#print axioms Atlas91.G86.step10_0C
#check Atlas91.G86.step10_0
#print axioms Atlas91.G86.step10_0
#check Atlas91.G86.step10_1C
#print axioms Atlas91.G86.step10_1C
#check Atlas91.G86.step10_1
#print axioms Atlas91.G86.step10_1
#check Atlas91.G86.step10_2C
#print axioms Atlas91.G86.step10_2C
#check Atlas91.G86.step10_2
#print axioms Atlas91.G86.step10_2
#check Atlas91.G86.step10_3C
#print axioms Atlas91.G86.step10_3C
#check Atlas91.G86.step10_3
#print axioms Atlas91.G86.step10_3
#check Atlas91.G86.step10_4C
#print axioms Atlas91.G86.step10_4C
#check Atlas91.G86.step10_4
#print axioms Atlas91.G86.step10_4
#check Atlas91.G86.step10_5C
#print axioms Atlas91.G86.step10_5C
#check Atlas91.G86.step10_5
#print axioms Atlas91.G86.step10_5
#check Atlas91.G86.batch10
#print axioms Atlas91.G86.batch10
#check Atlas91.G86.step11_0C
#print axioms Atlas91.G86.step11_0C
#check Atlas91.G86.step11_0
#print axioms Atlas91.G86.step11_0
#check Atlas91.G86.step11_1C
#print axioms Atlas91.G86.step11_1C
#check Atlas91.G86.step11_1
#print axioms Atlas91.G86.step11_1
#check Atlas91.G86.step11_2C
#print axioms Atlas91.G86.step11_2C
#check Atlas91.G86.step11_2
#print axioms Atlas91.G86.step11_2
#check Atlas91.G86.step11_3C
#print axioms Atlas91.G86.step11_3C
#check Atlas91.G86.step11_3
#print axioms Atlas91.G86.step11_3
#check Atlas91.G86.step11_4C
#print axioms Atlas91.G86.step11_4C
#check Atlas91.G86.step11_4
#print axioms Atlas91.G86.step11_4
#check Atlas91.G86.step11_5C
#print axioms Atlas91.G86.step11_5C
#check Atlas91.G86.step11_5
#print axioms Atlas91.G86.step11_5
#check Atlas91.G86.step11_6C
#print axioms Atlas91.G86.step11_6C
#check Atlas91.G86.step11_6
#print axioms Atlas91.G86.step11_6
#check Atlas91.G86.step11_7C
#print axioms Atlas91.G86.step11_7C
#check Atlas91.G86.step11_7
#print axioms Atlas91.G86.step11_7
#check Atlas91.G86.step11_8C
#print axioms Atlas91.G86.step11_8C
#check Atlas91.G86.step11_8
#print axioms Atlas91.G86.step11_8
#check Atlas91.G86.step11_9C
#print axioms Atlas91.G86.step11_9C
#check Atlas91.G86.step11_9
#print axioms Atlas91.G86.step11_9
#check Atlas91.G86.step11_10C
#print axioms Atlas91.G86.step11_10C
#check Atlas91.G86.step11_10
#print axioms Atlas91.G86.step11_10
#check Atlas91.G86.step11_11C
#print axioms Atlas91.G86.step11_11C
#check Atlas91.G86.step11_11
#print axioms Atlas91.G86.step11_11
#check Atlas91.G86.step11_12C
#print axioms Atlas91.G86.step11_12C
#check Atlas91.G86.step11_12
#print axioms Atlas91.G86.step11_12
#check Atlas91.G86.batch11
#print axioms Atlas91.G86.batch11
#check Atlas91.G86.step12_0C
#print axioms Atlas91.G86.step12_0C
#check Atlas91.G86.step12_0
#print axioms Atlas91.G86.step12_0
#check Atlas91.G86.step12_1C
#print axioms Atlas91.G86.step12_1C
#check Atlas91.G86.step12_1
#print axioms Atlas91.G86.step12_1
#check Atlas91.G86.step12_2C
#print axioms Atlas91.G86.step12_2C
#check Atlas91.G86.step12_2
#print axioms Atlas91.G86.step12_2
#check Atlas91.G86.step12_3C
#print axioms Atlas91.G86.step12_3C
#check Atlas91.G86.step12_3
#print axioms Atlas91.G86.step12_3
#check Atlas91.G86.step12_4C
#print axioms Atlas91.G86.step12_4C
#check Atlas91.G86.step12_4
#print axioms Atlas91.G86.step12_4
#check Atlas91.G86.step12_5C
#print axioms Atlas91.G86.step12_5C
#check Atlas91.G86.step12_5
#print axioms Atlas91.G86.step12_5
#check Atlas91.G86.batch12
#print axioms Atlas91.G86.batch12
#check Atlas91.G86.step13_0C
#print axioms Atlas91.G86.step13_0C
#check Atlas91.G86.step13_0
#print axioms Atlas91.G86.step13_0
#check Atlas91.G86.step13_1C
#print axioms Atlas91.G86.step13_1C
#check Atlas91.G86.step13_1
#print axioms Atlas91.G86.step13_1
#check Atlas91.G86.step13_2C
#print axioms Atlas91.G86.step13_2C
#check Atlas91.G86.step13_2
#print axioms Atlas91.G86.step13_2
#check Atlas91.G86.step13_3C
#print axioms Atlas91.G86.step13_3C
#check Atlas91.G86.step13_3
#print axioms Atlas91.G86.step13_3
#check Atlas91.G86.step13_4C
#print axioms Atlas91.G86.step13_4C
#check Atlas91.G86.step13_4
#print axioms Atlas91.G86.step13_4
#check Atlas91.G86.step13_5C
#print axioms Atlas91.G86.step13_5C
#check Atlas91.G86.step13_5
#print axioms Atlas91.G86.step13_5
#check Atlas91.G86.step13_6C
#print axioms Atlas91.G86.step13_6C
#check Atlas91.G86.step13_6
#print axioms Atlas91.G86.step13_6
#check Atlas91.G86.step13_7C
#print axioms Atlas91.G86.step13_7C
#check Atlas91.G86.step13_7
#print axioms Atlas91.G86.step13_7
#check Atlas91.G86.step13_8C
#print axioms Atlas91.G86.step13_8C
#check Atlas91.G86.step13_8
#print axioms Atlas91.G86.step13_8
#check Atlas91.G86.batch13
#print axioms Atlas91.G86.batch13
#check Atlas91.G86.covers
#print axioms Atlas91.G86.covers
#check Atlas91.G87.enumerated
#print axioms Atlas91.G87.enumerated
#check Atlas91.G87.size
#print axioms Atlas91.G87.size
#check Atlas91.G87.step0_0C
#print axioms Atlas91.G87.step0_0C
#check Atlas91.G87.step0_0
#print axioms Atlas91.G87.step0_0
#check Atlas91.G87.batch0
#print axioms Atlas91.G87.batch0
#check Atlas91.G87.step1_0C
#print axioms Atlas91.G87.step1_0C
#check Atlas91.G87.step1_0
#print axioms Atlas91.G87.step1_0
#check Atlas91.G87.batch1
#print axioms Atlas91.G87.batch1
#check Atlas91.G87.step2_0C
#print axioms Atlas91.G87.step2_0C
#check Atlas91.G87.step2_0
#print axioms Atlas91.G87.step2_0
#check Atlas91.G87.step2_1C
#print axioms Atlas91.G87.step2_1C
#check Atlas91.G87.step2_1
#print axioms Atlas91.G87.step2_1
#check Atlas91.G87.batch2
#print axioms Atlas91.G87.batch2
#check Atlas91.G87.step3_0C
#print axioms Atlas91.G87.step3_0C
#check Atlas91.G87.step3_0
#print axioms Atlas91.G87.step3_0
#check Atlas91.G87.step3_1C
#print axioms Atlas91.G87.step3_1C
#check Atlas91.G87.step3_1
#print axioms Atlas91.G87.step3_1
#check Atlas91.G87.batch3
#print axioms Atlas91.G87.batch3
#check Atlas91.G87.step4_0C
#print axioms Atlas91.G87.step4_0C
#check Atlas91.G87.step4_0
#print axioms Atlas91.G87.step4_0
#check Atlas91.G87.step4_1C
#print axioms Atlas91.G87.step4_1C
#check Atlas91.G87.step4_1
#print axioms Atlas91.G87.step4_1
#check Atlas91.G87.batch4
#print axioms Atlas91.G87.batch4
#check Atlas91.G87.step5_0C
#print axioms Atlas91.G87.step5_0C
#check Atlas91.G87.step5_0
#print axioms Atlas91.G87.step5_0
#check Atlas91.G87.step5_1C
#print axioms Atlas91.G87.step5_1C
#check Atlas91.G87.step5_1
#print axioms Atlas91.G87.step5_1
#check Atlas91.G87.step5_2C
#print axioms Atlas91.G87.step5_2C
#check Atlas91.G87.step5_2
#print axioms Atlas91.G87.step5_2
#check Atlas91.G87.step5_3C
#print axioms Atlas91.G87.step5_3C
#check Atlas91.G87.step5_3
#print axioms Atlas91.G87.step5_3
#check Atlas91.G87.step5_4C
#print axioms Atlas91.G87.step5_4C
#check Atlas91.G87.step5_4
#print axioms Atlas91.G87.step5_4
#check Atlas91.G87.step5_5C
#print axioms Atlas91.G87.step5_5C
#check Atlas91.G87.step5_5
#print axioms Atlas91.G87.step5_5
#check Atlas91.G87.batch5
#print axioms Atlas91.G87.batch5
#check Atlas91.G87.step6_0C
#print axioms Atlas91.G87.step6_0C
#check Atlas91.G87.step6_0
#print axioms Atlas91.G87.step6_0
#check Atlas91.G87.step6_1C
#print axioms Atlas91.G87.step6_1C
#check Atlas91.G87.step6_1
#print axioms Atlas91.G87.step6_1
#check Atlas91.G87.batch6
#print axioms Atlas91.G87.batch6
#check Atlas91.G87.step7_0C
#print axioms Atlas91.G87.step7_0C
#check Atlas91.G87.step7_0
#print axioms Atlas91.G87.step7_0
#check Atlas91.G87.step7_1C
#print axioms Atlas91.G87.step7_1C
#check Atlas91.G87.step7_1
#print axioms Atlas91.G87.step7_1
#check Atlas91.G87.step7_2C
#print axioms Atlas91.G87.step7_2C
#check Atlas91.G87.step7_2
#print axioms Atlas91.G87.step7_2
#check Atlas91.G87.step7_3C
#print axioms Atlas91.G87.step7_3C
#check Atlas91.G87.step7_3
#print axioms Atlas91.G87.step7_3
#check Atlas91.G87.batch7
#print axioms Atlas91.G87.batch7
#check Atlas91.G87.step8_0C
#print axioms Atlas91.G87.step8_0C
#check Atlas91.G87.step8_0
#print axioms Atlas91.G87.step8_0
#check Atlas91.G87.step8_1C
#print axioms Atlas91.G87.step8_1C
#check Atlas91.G87.step8_1
#print axioms Atlas91.G87.step8_1
#check Atlas91.G87.step8_2C
#print axioms Atlas91.G87.step8_2C
#check Atlas91.G87.step8_2
#print axioms Atlas91.G87.step8_2
#check Atlas91.G87.step8_3C
#print axioms Atlas91.G87.step8_3C
#check Atlas91.G87.step8_3
#print axioms Atlas91.G87.step8_3
#check Atlas91.G87.step8_4C
#print axioms Atlas91.G87.step8_4C
#check Atlas91.G87.step8_4
#print axioms Atlas91.G87.step8_4
#check Atlas91.G87.step8_5C
#print axioms Atlas91.G87.step8_5C
#check Atlas91.G87.step8_5
#print axioms Atlas91.G87.step8_5
#check Atlas91.G87.batch8
#print axioms Atlas91.G87.batch8
#check Atlas91.G87.step9_0C
#print axioms Atlas91.G87.step9_0C
#check Atlas91.G87.step9_0
#print axioms Atlas91.G87.step9_0
#check Atlas91.G87.step9_1C
#print axioms Atlas91.G87.step9_1C
#check Atlas91.G87.step9_1
#print axioms Atlas91.G87.step9_1
#check Atlas91.G87.step9_2C
#print axioms Atlas91.G87.step9_2C
#check Atlas91.G87.step9_2
#print axioms Atlas91.G87.step9_2
#check Atlas91.G87.batch9
#print axioms Atlas91.G87.batch9
#check Atlas91.G87.step10_0C
#print axioms Atlas91.G87.step10_0C
#check Atlas91.G87.step10_0
#print axioms Atlas91.G87.step10_0
#check Atlas91.G87.step10_1C
#print axioms Atlas91.G87.step10_1C
#check Atlas91.G87.step10_1
#print axioms Atlas91.G87.step10_1
#check Atlas91.G87.step10_2C
#print axioms Atlas91.G87.step10_2C
#check Atlas91.G87.step10_2
#print axioms Atlas91.G87.step10_2
#check Atlas91.G87.step10_3C
#print axioms Atlas91.G87.step10_3C
#check Atlas91.G87.step10_3
#print axioms Atlas91.G87.step10_3
#check Atlas91.G87.batch10
#print axioms Atlas91.G87.batch10
#check Atlas91.G87.step11_0C
#print axioms Atlas91.G87.step11_0C
#check Atlas91.G87.step11_0
#print axioms Atlas91.G87.step11_0
#check Atlas91.G87.step11_1C
#print axioms Atlas91.G87.step11_1C
#check Atlas91.G87.step11_1
#print axioms Atlas91.G87.step11_1
#check Atlas91.G87.step11_2C
#print axioms Atlas91.G87.step11_2C
#check Atlas91.G87.step11_2
#print axioms Atlas91.G87.step11_2
#check Atlas91.G87.step11_3C
#print axioms Atlas91.G87.step11_3C
#check Atlas91.G87.step11_3
#print axioms Atlas91.G87.step11_3
#check Atlas91.G87.batch11
#print axioms Atlas91.G87.batch11
#check Atlas91.G87.step12_0C
#print axioms Atlas91.G87.step12_0C
#check Atlas91.G87.step12_0
#print axioms Atlas91.G87.step12_0
#check Atlas91.G87.step12_1C
#print axioms Atlas91.G87.step12_1C
#check Atlas91.G87.step12_1
#print axioms Atlas91.G87.step12_1
#check Atlas91.G87.step12_2C
#print axioms Atlas91.G87.step12_2C
#check Atlas91.G87.step12_2
#print axioms Atlas91.G87.step12_2
#check Atlas91.G87.batch12
#print axioms Atlas91.G87.batch12
#check Atlas91.G87.step13_0C
#print axioms Atlas91.G87.step13_0C
#check Atlas91.G87.step13_0
#print axioms Atlas91.G87.step13_0
#check Atlas91.G87.step13_1C
#print axioms Atlas91.G87.step13_1C
#check Atlas91.G87.step13_1
#print axioms Atlas91.G87.step13_1
#check Atlas91.G87.step13_2C
#print axioms Atlas91.G87.step13_2C
#check Atlas91.G87.step13_2
#print axioms Atlas91.G87.step13_2
#check Atlas91.G87.step13_3C
#print axioms Atlas91.G87.step13_3C
#check Atlas91.G87.step13_3
#print axioms Atlas91.G87.step13_3
#check Atlas91.G87.step13_4C
#print axioms Atlas91.G87.step13_4C
#check Atlas91.G87.step13_4
#print axioms Atlas91.G87.step13_4
#check Atlas91.G87.step13_5C
#print axioms Atlas91.G87.step13_5C
#check Atlas91.G87.step13_5
#print axioms Atlas91.G87.step13_5
#check Atlas91.G87.batch13
#print axioms Atlas91.G87.batch13
#check Atlas91.G87.step14_0C
#print axioms Atlas91.G87.step14_0C
#check Atlas91.G87.step14_0
#print axioms Atlas91.G87.step14_0
#check Atlas91.G87.step14_1C
#print axioms Atlas91.G87.step14_1C
#check Atlas91.G87.step14_1
#print axioms Atlas91.G87.step14_1
#check Atlas91.G87.step14_2C
#print axioms Atlas91.G87.step14_2C
#check Atlas91.G87.step14_2
#print axioms Atlas91.G87.step14_2
#check Atlas91.G87.batch14
#print axioms Atlas91.G87.batch14
#check Atlas91.G87.step15_0C
#print axioms Atlas91.G87.step15_0C
#check Atlas91.G87.step15_0
#print axioms Atlas91.G87.step15_0
#check Atlas91.G87.step15_1C
#print axioms Atlas91.G87.step15_1C
#check Atlas91.G87.step15_1
#print axioms Atlas91.G87.step15_1
#check Atlas91.G87.step15_2C
#print axioms Atlas91.G87.step15_2C
#check Atlas91.G87.step15_2
#print axioms Atlas91.G87.step15_2
#check Atlas91.G87.step15_3C
#print axioms Atlas91.G87.step15_3C
#check Atlas91.G87.step15_3
#print axioms Atlas91.G87.step15_3
#check Atlas91.G87.batch15
#print axioms Atlas91.G87.batch15
#check Atlas91.G87.step16_0C
#print axioms Atlas91.G87.step16_0C
#check Atlas91.G87.step16_0
#print axioms Atlas91.G87.step16_0
#check Atlas91.G87.step16_1C
#print axioms Atlas91.G87.step16_1C
#check Atlas91.G87.step16_1
#print axioms Atlas91.G87.step16_1
#check Atlas91.G87.step16_2C
#print axioms Atlas91.G87.step16_2C
#check Atlas91.G87.step16_2
#print axioms Atlas91.G87.step16_2
#check Atlas91.G87.step16_3C
#print axioms Atlas91.G87.step16_3C
#check Atlas91.G87.step16_3
#print axioms Atlas91.G87.step16_3
#check Atlas91.G87.batch16
#print axioms Atlas91.G87.batch16
#check Atlas91.G87.step17_0C
#print axioms Atlas91.G87.step17_0C
#check Atlas91.G87.step17_0
#print axioms Atlas91.G87.step17_0
#check Atlas91.G87.step17_1C
#print axioms Atlas91.G87.step17_1C
#check Atlas91.G87.step17_1
#print axioms Atlas91.G87.step17_1
#check Atlas91.G87.step17_2C
#print axioms Atlas91.G87.step17_2C
#check Atlas91.G87.step17_2
#print axioms Atlas91.G87.step17_2
#check Atlas91.G87.step17_3C
#print axioms Atlas91.G87.step17_3C
#check Atlas91.G87.step17_3
#print axioms Atlas91.G87.step17_3
#check Atlas91.G87.step17_4C
#print axioms Atlas91.G87.step17_4C
#check Atlas91.G87.step17_4
#print axioms Atlas91.G87.step17_4
#check Atlas91.G87.batch17
#print axioms Atlas91.G87.batch17
#check Atlas91.G87.step18_0C
#print axioms Atlas91.G87.step18_0C
#check Atlas91.G87.step18_0
#print axioms Atlas91.G87.step18_0
#check Atlas91.G87.step18_1C
#print axioms Atlas91.G87.step18_1C
#check Atlas91.G87.step18_1
#print axioms Atlas91.G87.step18_1
#check Atlas91.G87.step18_2C
#print axioms Atlas91.G87.step18_2C
#check Atlas91.G87.step18_2
#print axioms Atlas91.G87.step18_2
#check Atlas91.G87.step18_3C
#print axioms Atlas91.G87.step18_3C
#check Atlas91.G87.step18_3
#print axioms Atlas91.G87.step18_3
#check Atlas91.G87.step18_4C
#print axioms Atlas91.G87.step18_4C
#check Atlas91.G87.step18_4
#print axioms Atlas91.G87.step18_4
#check Atlas91.G87.step18_5C
#print axioms Atlas91.G87.step18_5C
#check Atlas91.G87.step18_5
#print axioms Atlas91.G87.step18_5
#check Atlas91.G87.batch18
#print axioms Atlas91.G87.batch18
#check Atlas91.G87.step19_0C
#print axioms Atlas91.G87.step19_0C
#check Atlas91.G87.step19_0
#print axioms Atlas91.G87.step19_0
#check Atlas91.G87.step19_1C
#print axioms Atlas91.G87.step19_1C
#check Atlas91.G87.step19_1
#print axioms Atlas91.G87.step19_1
#check Atlas91.G87.step19_2C
#print axioms Atlas91.G87.step19_2C
#check Atlas91.G87.step19_2
#print axioms Atlas91.G87.step19_2
#check Atlas91.G87.step19_3C
#print axioms Atlas91.G87.step19_3C
#check Atlas91.G87.step19_3
#print axioms Atlas91.G87.step19_3
#check Atlas91.G87.step19_4C
#print axioms Atlas91.G87.step19_4C
#check Atlas91.G87.step19_4
#print axioms Atlas91.G87.step19_4
#check Atlas91.G87.step19_5C
#print axioms Atlas91.G87.step19_5C
#check Atlas91.G87.step19_5
#print axioms Atlas91.G87.step19_5
#check Atlas91.G87.batch19
#print axioms Atlas91.G87.batch19
#check Atlas91.G87.step20_0C
#print axioms Atlas91.G87.step20_0C
#check Atlas91.G87.step20_0
#print axioms Atlas91.G87.step20_0
#check Atlas91.G87.step20_1C
#print axioms Atlas91.G87.step20_1C
#check Atlas91.G87.step20_1
#print axioms Atlas91.G87.step20_1
#check Atlas91.G87.step20_2C
#print axioms Atlas91.G87.step20_2C
#check Atlas91.G87.step20_2
#print axioms Atlas91.G87.step20_2
#check Atlas91.G87.step20_3C
#print axioms Atlas91.G87.step20_3C
#check Atlas91.G87.step20_3
#print axioms Atlas91.G87.step20_3
#check Atlas91.G87.step20_4C
#print axioms Atlas91.G87.step20_4C
#check Atlas91.G87.step20_4
#print axioms Atlas91.G87.step20_4
#check Atlas91.G87.step20_5C
#print axioms Atlas91.G87.step20_5C
#check Atlas91.G87.step20_5
#print axioms Atlas91.G87.step20_5
#check Atlas91.G87.batch20
#print axioms Atlas91.G87.batch20
#check Atlas91.G87.step21_0C
#print axioms Atlas91.G87.step21_0C
#check Atlas91.G87.step21_0
#print axioms Atlas91.G87.step21_0
#check Atlas91.G87.step21_1C
#print axioms Atlas91.G87.step21_1C
#check Atlas91.G87.step21_1
#print axioms Atlas91.G87.step21_1
#check Atlas91.G87.step21_2C
#print axioms Atlas91.G87.step21_2C
#check Atlas91.G87.step21_2
#print axioms Atlas91.G87.step21_2
#check Atlas91.G87.step21_3C
#print axioms Atlas91.G87.step21_3C
#check Atlas91.G87.step21_3
#print axioms Atlas91.G87.step21_3
#check Atlas91.G87.step21_4C
#print axioms Atlas91.G87.step21_4C
#check Atlas91.G87.step21_4
#print axioms Atlas91.G87.step21_4
#check Atlas91.G87.step21_5C
#print axioms Atlas91.G87.step21_5C
#check Atlas91.G87.step21_5
#print axioms Atlas91.G87.step21_5
#check Atlas91.G87.step21_6C
#print axioms Atlas91.G87.step21_6C
#check Atlas91.G87.step21_6
#print axioms Atlas91.G87.step21_6
#check Atlas91.G87.batch21
#print axioms Atlas91.G87.batch21
#check Atlas91.G87.step22_0C
#print axioms Atlas91.G87.step22_0C
#check Atlas91.G87.step22_0
#print axioms Atlas91.G87.step22_0
#check Atlas91.G87.step22_1C
#print axioms Atlas91.G87.step22_1C
#check Atlas91.G87.step22_1
#print axioms Atlas91.G87.step22_1
#check Atlas91.G87.step22_2C
#print axioms Atlas91.G87.step22_2C
#check Atlas91.G87.step22_2
#print axioms Atlas91.G87.step22_2
#check Atlas91.G87.step22_3C
#print axioms Atlas91.G87.step22_3C
#check Atlas91.G87.step22_3
#print axioms Atlas91.G87.step22_3
#check Atlas91.G87.step22_4C
#print axioms Atlas91.G87.step22_4C
#check Atlas91.G87.step22_4
#print axioms Atlas91.G87.step22_4
#check Atlas91.G87.batch22
#print axioms Atlas91.G87.batch22
#check Atlas91.G87.step23_0C
#print axioms Atlas91.G87.step23_0C
#check Atlas91.G87.step23_0
#print axioms Atlas91.G87.step23_0
#check Atlas91.G87.step23_1C
#print axioms Atlas91.G87.step23_1C
#check Atlas91.G87.step23_1
#print axioms Atlas91.G87.step23_1
#check Atlas91.G87.batch23
#print axioms Atlas91.G87.batch23
#check Atlas91.G87.step24_0C
#print axioms Atlas91.G87.step24_0C
#check Atlas91.G87.step24_0
#print axioms Atlas91.G87.step24_0
#check Atlas91.G87.step24_1C
#print axioms Atlas91.G87.step24_1C
#check Atlas91.G87.step24_1
#print axioms Atlas91.G87.step24_1
#check Atlas91.G87.step24_2C
#print axioms Atlas91.G87.step24_2C
#check Atlas91.G87.step24_2
#print axioms Atlas91.G87.step24_2
#check Atlas91.G87.step24_3C
#print axioms Atlas91.G87.step24_3C
#check Atlas91.G87.step24_3
#print axioms Atlas91.G87.step24_3
#check Atlas91.G87.batch24
#print axioms Atlas91.G87.batch24
#check Atlas91.G87.step25_0C
#print axioms Atlas91.G87.step25_0C
#check Atlas91.G87.step25_0
#print axioms Atlas91.G87.step25_0
#check Atlas91.G87.step25_1C
#print axioms Atlas91.G87.step25_1C
#check Atlas91.G87.step25_1
#print axioms Atlas91.G87.step25_1
#check Atlas91.G87.step25_2C
#print axioms Atlas91.G87.step25_2C
#check Atlas91.G87.step25_2
#print axioms Atlas91.G87.step25_2
#check Atlas91.G87.step25_3C
#print axioms Atlas91.G87.step25_3C
#check Atlas91.G87.step25_3
#print axioms Atlas91.G87.step25_3
#check Atlas91.G87.step25_4C
#print axioms Atlas91.G87.step25_4C
#check Atlas91.G87.step25_4
#print axioms Atlas91.G87.step25_4
#check Atlas91.G87.batch25
#print axioms Atlas91.G87.batch25
#check Atlas91.G87.step26_0C
#print axioms Atlas91.G87.step26_0C
#check Atlas91.G87.step26_0
#print axioms Atlas91.G87.step26_0
#check Atlas91.G87.step26_1C
#print axioms Atlas91.G87.step26_1C
#check Atlas91.G87.step26_1
#print axioms Atlas91.G87.step26_1
#check Atlas91.G87.step26_2C
#print axioms Atlas91.G87.step26_2C
#check Atlas91.G87.step26_2
#print axioms Atlas91.G87.step26_2
#check Atlas91.G87.step26_3C
#print axioms Atlas91.G87.step26_3C
#check Atlas91.G87.step26_3
#print axioms Atlas91.G87.step26_3
#check Atlas91.G87.step26_4C
#print axioms Atlas91.G87.step26_4C
#check Atlas91.G87.step26_4
#print axioms Atlas91.G87.step26_4
#check Atlas91.G87.batch26
#print axioms Atlas91.G87.batch26
#check Atlas91.G87.step27_0C
#print axioms Atlas91.G87.step27_0C
#check Atlas91.G87.step27_0
#print axioms Atlas91.G87.step27_0
#check Atlas91.G87.step27_1C
#print axioms Atlas91.G87.step27_1C
#check Atlas91.G87.step27_1
#print axioms Atlas91.G87.step27_1
#check Atlas91.G87.step27_2C
#print axioms Atlas91.G87.step27_2C
#check Atlas91.G87.step27_2
#print axioms Atlas91.G87.step27_2
#check Atlas91.G87.step27_3C
#print axioms Atlas91.G87.step27_3C
#check Atlas91.G87.step27_3
#print axioms Atlas91.G87.step27_3
#check Atlas91.G87.step27_4C
#print axioms Atlas91.G87.step27_4C
#check Atlas91.G87.step27_4
#print axioms Atlas91.G87.step27_4
#check Atlas91.G87.step27_5C
#print axioms Atlas91.G87.step27_5C
#check Atlas91.G87.step27_5
#print axioms Atlas91.G87.step27_5
#check Atlas91.G87.step27_6C
#print axioms Atlas91.G87.step27_6C
#check Atlas91.G87.step27_6
#print axioms Atlas91.G87.step27_6
#check Atlas91.G87.batch27
#print axioms Atlas91.G87.batch27
#check Atlas91.G87.step28_0C
#print axioms Atlas91.G87.step28_0C
#check Atlas91.G87.step28_0
#print axioms Atlas91.G87.step28_0
#check Atlas91.G87.step28_1C
#print axioms Atlas91.G87.step28_1C
#check Atlas91.G87.step28_1
#print axioms Atlas91.G87.step28_1
#check Atlas91.G87.step28_2C
#print axioms Atlas91.G87.step28_2C
#check Atlas91.G87.step28_2
#print axioms Atlas91.G87.step28_2
#check Atlas91.G87.step28_3C
#print axioms Atlas91.G87.step28_3C
#check Atlas91.G87.step28_3
#print axioms Atlas91.G87.step28_3
#check Atlas91.G87.step28_4C
#print axioms Atlas91.G87.step28_4C
#check Atlas91.G87.step28_4
#print axioms Atlas91.G87.step28_4
#check Atlas91.G87.batch28
#print axioms Atlas91.G87.batch28
#check Atlas91.G87.covers
#print axioms Atlas91.G87.covers
#check Atlas91.G88.enumerated
#print axioms Atlas91.G88.enumerated
#check Atlas91.G88.size
#print axioms Atlas91.G88.size
#check Atlas91.G88.ok0
#print axioms Atlas91.G88.ok0
#check Atlas91.G88.batch0
#print axioms Atlas91.G88.batch0
#check Atlas91.G88.step1_0C
#print axioms Atlas91.G88.step1_0C
#check Atlas91.G88.step1_0
#print axioms Atlas91.G88.step1_0
#check Atlas91.G88.step1_1C
#print axioms Atlas91.G88.step1_1C
#check Atlas91.G88.step1_1
#print axioms Atlas91.G88.step1_1
#check Atlas91.G88.step1_2C
#print axioms Atlas91.G88.step1_2C
#check Atlas91.G88.step1_2
#print axioms Atlas91.G88.step1_2
#check Atlas91.G88.batch1
#print axioms Atlas91.G88.batch1
#check Atlas91.G88.step2_0C
#print axioms Atlas91.G88.step2_0C
#check Atlas91.G88.step2_0
#print axioms Atlas91.G88.step2_0
#check Atlas91.G88.step2_1C
#print axioms Atlas91.G88.step2_1C
#check Atlas91.G88.step2_1
#print axioms Atlas91.G88.step2_1
#check Atlas91.G88.step2_2C
#print axioms Atlas91.G88.step2_2C
#check Atlas91.G88.step2_2
#print axioms Atlas91.G88.step2_2
#check Atlas91.G88.batch2
#print axioms Atlas91.G88.batch2
#check Atlas91.G88.step3_0C
#print axioms Atlas91.G88.step3_0C
#check Atlas91.G88.step3_0
#print axioms Atlas91.G88.step3_0
#check Atlas91.G88.step3_1C
#print axioms Atlas91.G88.step3_1C
#check Atlas91.G88.step3_1
#print axioms Atlas91.G88.step3_1
#check Atlas91.G88.step3_2C
#print axioms Atlas91.G88.step3_2C
#check Atlas91.G88.step3_2
#print axioms Atlas91.G88.step3_2
#check Atlas91.G88.batch3
#print axioms Atlas91.G88.batch3
#check Atlas91.G88.step4_0C
#print axioms Atlas91.G88.step4_0C
#check Atlas91.G88.step4_0
#print axioms Atlas91.G88.step4_0
#check Atlas91.G88.step4_1C
#print axioms Atlas91.G88.step4_1C
#check Atlas91.G88.step4_1
#print axioms Atlas91.G88.step4_1
#check Atlas91.G88.step4_2C
#print axioms Atlas91.G88.step4_2C
#check Atlas91.G88.step4_2
#print axioms Atlas91.G88.step4_2
#check Atlas91.G88.batch4
#print axioms Atlas91.G88.batch4
#check Atlas91.G88.step5_0C
#print axioms Atlas91.G88.step5_0C
#check Atlas91.G88.step5_0
#print axioms Atlas91.G88.step5_0
#check Atlas91.G88.step5_1C
#print axioms Atlas91.G88.step5_1C
#check Atlas91.G88.step5_1
#print axioms Atlas91.G88.step5_1
#check Atlas91.G88.step5_2C
#print axioms Atlas91.G88.step5_2C
#check Atlas91.G88.step5_2
#print axioms Atlas91.G88.step5_2
#check Atlas91.G88.batch5
#print axioms Atlas91.G88.batch5
#check Atlas91.G88.step6_0C
#print axioms Atlas91.G88.step6_0C
#check Atlas91.G88.step6_0
#print axioms Atlas91.G88.step6_0
#check Atlas91.G88.step6_1C
#print axioms Atlas91.G88.step6_1C
#check Atlas91.G88.step6_1
#print axioms Atlas91.G88.step6_1
#check Atlas91.G88.step6_2C
#print axioms Atlas91.G88.step6_2C
#check Atlas91.G88.step6_2
#print axioms Atlas91.G88.step6_2
#check Atlas91.G88.batch6
#print axioms Atlas91.G88.batch6
#check Atlas91.G88.step7_0C
#print axioms Atlas91.G88.step7_0C
#check Atlas91.G88.step7_0
#print axioms Atlas91.G88.step7_0
#check Atlas91.G88.step7_1C
#print axioms Atlas91.G88.step7_1C
#check Atlas91.G88.step7_1
#print axioms Atlas91.G88.step7_1
#check Atlas91.G88.step7_2C
#print axioms Atlas91.G88.step7_2C
#check Atlas91.G88.step7_2
#print axioms Atlas91.G88.step7_2
#check Atlas91.G88.batch7
#print axioms Atlas91.G88.batch7
#check Atlas91.G88.step8_0C
#print axioms Atlas91.G88.step8_0C
#check Atlas91.G88.step8_0
#print axioms Atlas91.G88.step8_0
#check Atlas91.G88.step8_1C
#print axioms Atlas91.G88.step8_1C
#check Atlas91.G88.step8_1
#print axioms Atlas91.G88.step8_1
#check Atlas91.G88.step8_2C
#print axioms Atlas91.G88.step8_2C
#check Atlas91.G88.step8_2
#print axioms Atlas91.G88.step8_2
#check Atlas91.G88.batch8
#print axioms Atlas91.G88.batch8
#check Atlas91.G88.step9_0C
#print axioms Atlas91.G88.step9_0C
#check Atlas91.G88.step9_0
#print axioms Atlas91.G88.step9_0
#check Atlas91.G88.step9_1C
#print axioms Atlas91.G88.step9_1C
#check Atlas91.G88.step9_1
#print axioms Atlas91.G88.step9_1
#check Atlas91.G88.step9_2C
#print axioms Atlas91.G88.step9_2C
#check Atlas91.G88.step9_2
#print axioms Atlas91.G88.step9_2
#check Atlas91.G88.batch9
#print axioms Atlas91.G88.batch9
#check Atlas91.G88.step10_0C
#print axioms Atlas91.G88.step10_0C
#check Atlas91.G88.step10_0
#print axioms Atlas91.G88.step10_0
#check Atlas91.G88.step10_1C
#print axioms Atlas91.G88.step10_1C
#check Atlas91.G88.step10_1
#print axioms Atlas91.G88.step10_1
#check Atlas91.G88.step10_2C
#print axioms Atlas91.G88.step10_2C
#check Atlas91.G88.step10_2
#print axioms Atlas91.G88.step10_2
#check Atlas91.G88.batch10
#print axioms Atlas91.G88.batch10
#check Atlas91.G88.step11_0C
#print axioms Atlas91.G88.step11_0C
#check Atlas91.G88.step11_0
#print axioms Atlas91.G88.step11_0
#check Atlas91.G88.step11_1C
#print axioms Atlas91.G88.step11_1C
#check Atlas91.G88.step11_1
#print axioms Atlas91.G88.step11_1
#check Atlas91.G88.step11_2C
#print axioms Atlas91.G88.step11_2C
#check Atlas91.G88.step11_2
#print axioms Atlas91.G88.step11_2
#check Atlas91.G88.batch11
#print axioms Atlas91.G88.batch11
#check Atlas91.G88.step12_0C
#print axioms Atlas91.G88.step12_0C
#check Atlas91.G88.step12_0
#print axioms Atlas91.G88.step12_0
#check Atlas91.G88.step12_1C
#print axioms Atlas91.G88.step12_1C
#check Atlas91.G88.step12_1
#print axioms Atlas91.G88.step12_1
#check Atlas91.G88.step12_2C
#print axioms Atlas91.G88.step12_2C
#check Atlas91.G88.step12_2
#print axioms Atlas91.G88.step12_2
#check Atlas91.G88.batch12
#print axioms Atlas91.G88.batch12
#check Atlas91.G88.step13_0C
#print axioms Atlas91.G88.step13_0C
#check Atlas91.G88.step13_0
#print axioms Atlas91.G88.step13_0
#check Atlas91.G88.step13_1C
#print axioms Atlas91.G88.step13_1C
#check Atlas91.G88.step13_1
#print axioms Atlas91.G88.step13_1
#check Atlas91.G88.step13_2C
#print axioms Atlas91.G88.step13_2C
#check Atlas91.G88.step13_2
#print axioms Atlas91.G88.step13_2
#check Atlas91.G88.batch13
#print axioms Atlas91.G88.batch13
#check Atlas91.G88.step14_0C
#print axioms Atlas91.G88.step14_0C
#check Atlas91.G88.step14_0
#print axioms Atlas91.G88.step14_0
#check Atlas91.G88.step14_1C
#print axioms Atlas91.G88.step14_1C
#check Atlas91.G88.step14_1
#print axioms Atlas91.G88.step14_1
#check Atlas91.G88.step14_2C
#print axioms Atlas91.G88.step14_2C
#check Atlas91.G88.step14_2
#print axioms Atlas91.G88.step14_2
#check Atlas91.G88.batch14
#print axioms Atlas91.G88.batch14
#check Atlas91.G88.step15_0C
#print axioms Atlas91.G88.step15_0C
#check Atlas91.G88.step15_0
#print axioms Atlas91.G88.step15_0
#check Atlas91.G88.step15_1C
#print axioms Atlas91.G88.step15_1C
#check Atlas91.G88.step15_1
#print axioms Atlas91.G88.step15_1
#check Atlas91.G88.step15_2C
#print axioms Atlas91.G88.step15_2C
#check Atlas91.G88.step15_2
#print axioms Atlas91.G88.step15_2
#check Atlas91.G88.batch15
#print axioms Atlas91.G88.batch15
#check Atlas91.G88.step16_0C
#print axioms Atlas91.G88.step16_0C
#check Atlas91.G88.step16_0
#print axioms Atlas91.G88.step16_0
#check Atlas91.G88.step16_1C
#print axioms Atlas91.G88.step16_1C
#check Atlas91.G88.step16_1
#print axioms Atlas91.G88.step16_1
#check Atlas91.G88.step16_2C
#print axioms Atlas91.G88.step16_2C
#check Atlas91.G88.step16_2
#print axioms Atlas91.G88.step16_2
#check Atlas91.G88.batch16
#print axioms Atlas91.G88.batch16
#check Atlas91.G88.step17_0C
#print axioms Atlas91.G88.step17_0C
#check Atlas91.G88.step17_0
#print axioms Atlas91.G88.step17_0
#check Atlas91.G88.step17_1C
#print axioms Atlas91.G88.step17_1C
#check Atlas91.G88.step17_1
#print axioms Atlas91.G88.step17_1
#check Atlas91.G88.step17_2C
#print axioms Atlas91.G88.step17_2C
#check Atlas91.G88.step17_2
#print axioms Atlas91.G88.step17_2
#check Atlas91.G88.batch17
#print axioms Atlas91.G88.batch17
#check Atlas91.G88.step18_0C
#print axioms Atlas91.G88.step18_0C
#check Atlas91.G88.step18_0
#print axioms Atlas91.G88.step18_0
#check Atlas91.G88.step18_1C
#print axioms Atlas91.G88.step18_1C
#check Atlas91.G88.step18_1
#print axioms Atlas91.G88.step18_1
#check Atlas91.G88.batch18
#print axioms Atlas91.G88.batch18
#check Atlas91.G88.step19_0C
#print axioms Atlas91.G88.step19_0C
#check Atlas91.G88.step19_0
#print axioms Atlas91.G88.step19_0
#check Atlas91.G88.step19_1C
#print axioms Atlas91.G88.step19_1C
#check Atlas91.G88.step19_1
#print axioms Atlas91.G88.step19_1
#check Atlas91.G88.step19_2C
#print axioms Atlas91.G88.step19_2C
#check Atlas91.G88.step19_2
#print axioms Atlas91.G88.step19_2
#check Atlas91.G88.batch19
#print axioms Atlas91.G88.batch19
#check Atlas91.G88.step20_0C
#print axioms Atlas91.G88.step20_0C
#check Atlas91.G88.step20_0
#print axioms Atlas91.G88.step20_0
#check Atlas91.G88.step20_1C
#print axioms Atlas91.G88.step20_1C
#check Atlas91.G88.step20_1
#print axioms Atlas91.G88.step20_1
#check Atlas91.G88.batch20
#print axioms Atlas91.G88.batch20
#check Atlas91.G88.step21_0C
#print axioms Atlas91.G88.step21_0C
#check Atlas91.G88.step21_0
#print axioms Atlas91.G88.step21_0
#check Atlas91.G88.step21_1C
#print axioms Atlas91.G88.step21_1C
#check Atlas91.G88.step21_1
#print axioms Atlas91.G88.step21_1
#check Atlas91.G88.step21_2C
#print axioms Atlas91.G88.step21_2C
#check Atlas91.G88.step21_2
#print axioms Atlas91.G88.step21_2
#check Atlas91.G88.batch21
#print axioms Atlas91.G88.batch21
#check Atlas91.G88.step22_0C
#print axioms Atlas91.G88.step22_0C
#check Atlas91.G88.step22_0
#print axioms Atlas91.G88.step22_0
#check Atlas91.G88.step22_1C
#print axioms Atlas91.G88.step22_1C
#check Atlas91.G88.step22_1
#print axioms Atlas91.G88.step22_1
#check Atlas91.G88.step22_2C
#print axioms Atlas91.G88.step22_2C
#check Atlas91.G88.step22_2
#print axioms Atlas91.G88.step22_2
#check Atlas91.G88.batch22
#print axioms Atlas91.G88.batch22
#check Atlas91.G88.step23_0C
#print axioms Atlas91.G88.step23_0C
#check Atlas91.G88.step23_0
#print axioms Atlas91.G88.step23_0
#check Atlas91.G88.step23_1C
#print axioms Atlas91.G88.step23_1C
#check Atlas91.G88.step23_1
#print axioms Atlas91.G88.step23_1
#check Atlas91.G88.batch23
#print axioms Atlas91.G88.batch23
#check Atlas91.G88.step24_0C
#print axioms Atlas91.G88.step24_0C
#check Atlas91.G88.step24_0
#print axioms Atlas91.G88.step24_0
#check Atlas91.G88.step24_1C
#print axioms Atlas91.G88.step24_1C
#check Atlas91.G88.step24_1
#print axioms Atlas91.G88.step24_1
#check Atlas91.G88.step24_2C
#print axioms Atlas91.G88.step24_2C
#check Atlas91.G88.step24_2
#print axioms Atlas91.G88.step24_2
#check Atlas91.G88.batch24
#print axioms Atlas91.G88.batch24
#check Atlas91.G88.step25_0C
#print axioms Atlas91.G88.step25_0C
#check Atlas91.G88.step25_0
#print axioms Atlas91.G88.step25_0
#check Atlas91.G88.step25_1C
#print axioms Atlas91.G88.step25_1C
#check Atlas91.G88.step25_1
#print axioms Atlas91.G88.step25_1
#check Atlas91.G88.step25_2C
#print axioms Atlas91.G88.step25_2C
#check Atlas91.G88.step25_2
#print axioms Atlas91.G88.step25_2
#check Atlas91.G88.batch25
#print axioms Atlas91.G88.batch25
#check Atlas91.G88.step26_0C
#print axioms Atlas91.G88.step26_0C
#check Atlas91.G88.step26_0
#print axioms Atlas91.G88.step26_0
#check Atlas91.G88.step26_1C
#print axioms Atlas91.G88.step26_1C
#check Atlas91.G88.step26_1
#print axioms Atlas91.G88.step26_1
#check Atlas91.G88.batch26
#print axioms Atlas91.G88.batch26
#check Atlas91.G88.step27_0C
#print axioms Atlas91.G88.step27_0C
#check Atlas91.G88.step27_0
#print axioms Atlas91.G88.step27_0
#check Atlas91.G88.step27_1C
#print axioms Atlas91.G88.step27_1C
#check Atlas91.G88.step27_1
#print axioms Atlas91.G88.step27_1
#check Atlas91.G88.step27_2C
#print axioms Atlas91.G88.step27_2C
#check Atlas91.G88.step27_2
#print axioms Atlas91.G88.step27_2
#check Atlas91.G88.batch27
#print axioms Atlas91.G88.batch27
#check Atlas91.G88.step28_0C
#print axioms Atlas91.G88.step28_0C
#check Atlas91.G88.step28_0
#print axioms Atlas91.G88.step28_0
#check Atlas91.G88.step28_1C
#print axioms Atlas91.G88.step28_1C
#check Atlas91.G88.step28_1
#print axioms Atlas91.G88.step28_1
#check Atlas91.G88.step28_2C
#print axioms Atlas91.G88.step28_2C
#check Atlas91.G88.step28_2
#print axioms Atlas91.G88.step28_2
#check Atlas91.G88.batch28
#print axioms Atlas91.G88.batch28
#check Atlas91.G88.step29_0C
#print axioms Atlas91.G88.step29_0C
#check Atlas91.G88.step29_0
#print axioms Atlas91.G88.step29_0
#check Atlas91.G88.step29_1C
#print axioms Atlas91.G88.step29_1C
#check Atlas91.G88.step29_1
#print axioms Atlas91.G88.step29_1
#check Atlas91.G88.step29_2C
#print axioms Atlas91.G88.step29_2C
#check Atlas91.G88.step29_2
#print axioms Atlas91.G88.step29_2
#check Atlas91.G88.batch29
#print axioms Atlas91.G88.batch29
#check Atlas91.G88.step30_0C
#print axioms Atlas91.G88.step30_0C
#check Atlas91.G88.step30_0
#print axioms Atlas91.G88.step30_0
#check Atlas91.G88.step30_1C
#print axioms Atlas91.G88.step30_1C
#check Atlas91.G88.step30_1
#print axioms Atlas91.G88.step30_1
#check Atlas91.G88.step30_2C
#print axioms Atlas91.G88.step30_2C
#check Atlas91.G88.step30_2
#print axioms Atlas91.G88.step30_2
#check Atlas91.G88.batch30
#print axioms Atlas91.G88.batch30
#check Atlas91.G88.step31_0C
#print axioms Atlas91.G88.step31_0C
#check Atlas91.G88.step31_0
#print axioms Atlas91.G88.step31_0
#check Atlas91.G88.step31_1C
#print axioms Atlas91.G88.step31_1C
#check Atlas91.G88.step31_1
#print axioms Atlas91.G88.step31_1
#check Atlas91.G88.batch31
#print axioms Atlas91.G88.batch31
#check Atlas91.G88.step32_0C
#print axioms Atlas91.G88.step32_0C
#check Atlas91.G88.step32_0
#print axioms Atlas91.G88.step32_0
#check Atlas91.G88.step32_1C
#print axioms Atlas91.G88.step32_1C
#check Atlas91.G88.step32_1
#print axioms Atlas91.G88.step32_1
#check Atlas91.G88.step32_2C
#print axioms Atlas91.G88.step32_2C
#check Atlas91.G88.step32_2
#print axioms Atlas91.G88.step32_2
#check Atlas91.G88.batch32
#print axioms Atlas91.G88.batch32
#check Atlas91.G88.step33_0C
#print axioms Atlas91.G88.step33_0C
#check Atlas91.G88.step33_0
#print axioms Atlas91.G88.step33_0
#check Atlas91.G88.step33_1C
#print axioms Atlas91.G88.step33_1C
#check Atlas91.G88.step33_1
#print axioms Atlas91.G88.step33_1
#check Atlas91.G88.step33_2C
#print axioms Atlas91.G88.step33_2C
#check Atlas91.G88.step33_2
#print axioms Atlas91.G88.step33_2
#check Atlas91.G88.batch33
#print axioms Atlas91.G88.batch33
#check Atlas91.G88.step34_0C
#print axioms Atlas91.G88.step34_0C
#check Atlas91.G88.step34_0
#print axioms Atlas91.G88.step34_0
#check Atlas91.G88.step34_1C
#print axioms Atlas91.G88.step34_1C
#check Atlas91.G88.step34_1
#print axioms Atlas91.G88.step34_1
#check Atlas91.G88.step34_2C
#print axioms Atlas91.G88.step34_2C
#check Atlas91.G88.step34_2
#print axioms Atlas91.G88.step34_2
#check Atlas91.G88.batch34
#print axioms Atlas91.G88.batch34
#check Atlas91.G88.step35_0C
#print axioms Atlas91.G88.step35_0C
#check Atlas91.G88.step35_0
#print axioms Atlas91.G88.step35_0
#check Atlas91.G88.step35_1C
#print axioms Atlas91.G88.step35_1C
#check Atlas91.G88.step35_1
#print axioms Atlas91.G88.step35_1
#check Atlas91.G88.step35_2C
#print axioms Atlas91.G88.step35_2C
#check Atlas91.G88.step35_2
#print axioms Atlas91.G88.step35_2
#check Atlas91.G88.batch35
#print axioms Atlas91.G88.batch35
#check Atlas91.G88.step36_0C
#print axioms Atlas91.G88.step36_0C
#check Atlas91.G88.step36_0
#print axioms Atlas91.G88.step36_0
#check Atlas91.G88.step36_1C
#print axioms Atlas91.G88.step36_1C
#check Atlas91.G88.step36_1
#print axioms Atlas91.G88.step36_1
#check Atlas91.G88.step36_2C
#print axioms Atlas91.G88.step36_2C
#check Atlas91.G88.step36_2
#print axioms Atlas91.G88.step36_2
#check Atlas91.G88.batch36
#print axioms Atlas91.G88.batch36
#check Atlas91.G88.step37_0C
#print axioms Atlas91.G88.step37_0C
#check Atlas91.G88.step37_0
#print axioms Atlas91.G88.step37_0
#check Atlas91.G88.step37_1C
#print axioms Atlas91.G88.step37_1C
#check Atlas91.G88.step37_1
#print axioms Atlas91.G88.step37_1
#check Atlas91.G88.step37_2C
#print axioms Atlas91.G88.step37_2C
#check Atlas91.G88.step37_2
#print axioms Atlas91.G88.step37_2
#check Atlas91.G88.batch37
#print axioms Atlas91.G88.batch37
#check Atlas91.G88.step38_0C
#print axioms Atlas91.G88.step38_0C
#check Atlas91.G88.step38_0
#print axioms Atlas91.G88.step38_0
#check Atlas91.G88.step38_1C
#print axioms Atlas91.G88.step38_1C
#check Atlas91.G88.step38_1
#print axioms Atlas91.G88.step38_1
#check Atlas91.G88.step38_2C
#print axioms Atlas91.G88.step38_2C
#check Atlas91.G88.step38_2
#print axioms Atlas91.G88.step38_2
#check Atlas91.G88.batch38
#print axioms Atlas91.G88.batch38
#check Atlas91.G88.step39_0C
#print axioms Atlas91.G88.step39_0C
#check Atlas91.G88.step39_0
#print axioms Atlas91.G88.step39_0
#check Atlas91.G88.step39_1C
#print axioms Atlas91.G88.step39_1C
#check Atlas91.G88.step39_1
#print axioms Atlas91.G88.step39_1
#check Atlas91.G88.step39_2C
#print axioms Atlas91.G88.step39_2C
#check Atlas91.G88.step39_2
#print axioms Atlas91.G88.step39_2
#check Atlas91.G88.batch39
#print axioms Atlas91.G88.batch39
#check Atlas91.G88.step40_0C
#print axioms Atlas91.G88.step40_0C
#check Atlas91.G88.step40_0
#print axioms Atlas91.G88.step40_0
#check Atlas91.G88.step40_1C
#print axioms Atlas91.G88.step40_1C
#check Atlas91.G88.step40_1
#print axioms Atlas91.G88.step40_1
#check Atlas91.G88.step40_2C
#print axioms Atlas91.G88.step40_2C
#check Atlas91.G88.step40_2
#print axioms Atlas91.G88.step40_2
#check Atlas91.G88.batch40
#print axioms Atlas91.G88.batch40
#check Atlas91.G88.step41_0C
#print axioms Atlas91.G88.step41_0C
#check Atlas91.G88.step41_0
#print axioms Atlas91.G88.step41_0
#check Atlas91.G88.step41_1C
#print axioms Atlas91.G88.step41_1C
#check Atlas91.G88.step41_1
#print axioms Atlas91.G88.step41_1
#check Atlas91.G88.step41_2C
#print axioms Atlas91.G88.step41_2C
#check Atlas91.G88.step41_2
#print axioms Atlas91.G88.step41_2
#check Atlas91.G88.batch41
#print axioms Atlas91.G88.batch41
#check Atlas91.G88.step42_0C
#print axioms Atlas91.G88.step42_0C
#check Atlas91.G88.step42_0
#print axioms Atlas91.G88.step42_0
#check Atlas91.G88.step42_1C
#print axioms Atlas91.G88.step42_1C
#check Atlas91.G88.step42_1
#print axioms Atlas91.G88.step42_1
#check Atlas91.G88.step42_2C
#print axioms Atlas91.G88.step42_2C
#check Atlas91.G88.step42_2
#print axioms Atlas91.G88.step42_2
#check Atlas91.G88.batch42
#print axioms Atlas91.G88.batch42
#check Atlas91.G88.step43_0C
#print axioms Atlas91.G88.step43_0C
#check Atlas91.G88.step43_0
#print axioms Atlas91.G88.step43_0
#check Atlas91.G88.step43_1C
#print axioms Atlas91.G88.step43_1C
#check Atlas91.G88.step43_1
#print axioms Atlas91.G88.step43_1
#check Atlas91.G88.step43_2C
#print axioms Atlas91.G88.step43_2C
#check Atlas91.G88.step43_2
#print axioms Atlas91.G88.step43_2
#check Atlas91.G88.batch43
#print axioms Atlas91.G88.batch43
#check Atlas91.G88.step44_0C
#print axioms Atlas91.G88.step44_0C
#check Atlas91.G88.step44_0
#print axioms Atlas91.G88.step44_0
#check Atlas91.G88.step44_1C
#print axioms Atlas91.G88.step44_1C
#check Atlas91.G88.step44_1
#print axioms Atlas91.G88.step44_1
#check Atlas91.G88.step44_2C
#print axioms Atlas91.G88.step44_2C
#check Atlas91.G88.step44_2
#print axioms Atlas91.G88.step44_2
#check Atlas91.G88.batch44
#print axioms Atlas91.G88.batch44
#check Atlas91.G88.step45_0C
#print axioms Atlas91.G88.step45_0C
#check Atlas91.G88.step45_0
#print axioms Atlas91.G88.step45_0
#check Atlas91.G88.step45_1C
#print axioms Atlas91.G88.step45_1C
#check Atlas91.G88.step45_1
#print axioms Atlas91.G88.step45_1
#check Atlas91.G88.batch45
#print axioms Atlas91.G88.batch45
#check Atlas91.G88.covers
#print axioms Atlas91.G88.covers
#check Atlas91.sizeEight
#print axioms Atlas91.sizeEight
#check Atlas91.coversEight
#print axioms Atlas91.coversEight
#check Atlas91.actualEight
#print axioms Atlas91.actualEight
#check Atlas91.excludeEight
#print axioms Atlas91.excludeEight
#check Motion94.realize
#print axioms Motion94.realize
#check Motion94.finite
#print axioms Motion94.finite
#check Motion94.general
#print axioms Motion94.general
#check Motion94.seven
#print axioms Motion94.seven
#check Motion94.eight
#print axioms Motion94.eight
#check Mirror95.other
#print axioms Mirror95.other
#check Mirror95.turnOver
#print axioms Mirror95.turnOver
#check Mirror95.safe
#print axioms Mirror95.safe
#check Mirror95.choose
#print axioms Mirror95.choose
#check Mirror95.fixedList
#print axioms Mirror95.fixedList
#check Mirror95.quotient
#print axioms Mirror95.quotient
#check Mirror95.sufficient
#print axioms Mirror95.sufficient
#check Mirror95.countSeven
#print axioms Mirror95.countSeven
#check Mirror95.lessSeven
#print axioms Mirror95.lessSeven
#check Mirror95.reduceSeven
#print axioms Mirror95.reduceSeven
#check Mirror95.countEight
#print axioms Mirror95.countEight
#check Mirror95.lessEight
#print axioms Mirror95.lessEight
#check Mirror95.reduceEight
#print axioms Mirror95.reduceEight
#check Mirror95.reduceNine
#print axioms Mirror95.reduceNine
#check Stabilizer7Part0.valid0
#print axioms Stabilizer7Part0.valid0
#check Stabilizer7Part0.valid1
#print axioms Stabilizer7Part0.valid1
#check Stabilizer7Part0.valid2
#print axioms Stabilizer7Part0.valid2
#check Stabilizer7Part0.valid3
#print axioms Stabilizer7Part0.valid3
#check Stabilizer7Part0.valid4
#print axioms Stabilizer7Part0.valid4
#check Stabilizer7Part0.valid5
#print axioms Stabilizer7Part0.valid5
#check Stabilizer7Part0.valid6
#print axioms Stabilizer7Part0.valid6
#check Stabilizer7Part0.valid7
#print axioms Stabilizer7Part0.valid7
#check Stabilizer7Part0.valid8
#print axioms Stabilizer7Part0.valid8
#check Stabilizer7Part0.valid9
#print axioms Stabilizer7Part0.valid9
#check Stabilizer7Part0.valid10
#print axioms Stabilizer7Part0.valid10
#check Stabilizer7Part0.valid11
#print axioms Stabilizer7Part0.valid11
#check Stabilizer7Part0.valid12
#print axioms Stabilizer7Part0.valid12
#check Stabilizer7Part0.count
#print axioms Stabilizer7Part0.count
#check Stabilizer7Part0.sound
#print axioms Stabilizer7Part0.sound
#check Stabilizer7Part1.valid0
#print axioms Stabilizer7Part1.valid0
#check Stabilizer7Part1.valid1
#print axioms Stabilizer7Part1.valid1
#check Stabilizer7Part1.valid2
#print axioms Stabilizer7Part1.valid2
#check Stabilizer7Part1.valid3
#print axioms Stabilizer7Part1.valid3
#check Stabilizer7Part1.valid4
#print axioms Stabilizer7Part1.valid4
#check Stabilizer7Part1.valid5
#print axioms Stabilizer7Part1.valid5
#check Stabilizer7Part1.valid6
#print axioms Stabilizer7Part1.valid6
#check Stabilizer7Part1.valid7
#print axioms Stabilizer7Part1.valid7
#check Stabilizer7Part1.valid8
#print axioms Stabilizer7Part1.valid8
#check Stabilizer7Part1.valid9
#print axioms Stabilizer7Part1.valid9
#check Stabilizer7Part1.valid10
#print axioms Stabilizer7Part1.valid10
#check Stabilizer7Part1.valid11
#print axioms Stabilizer7Part1.valid11
#check Stabilizer7Part1.valid12
#print axioms Stabilizer7Part1.valid12
#check Stabilizer7Part1.count
#print axioms Stabilizer7Part1.count
#check Stabilizer7Part1.sound
#print axioms Stabilizer7Part1.sound
#check Stabilizer7Part2.valid0
#print axioms Stabilizer7Part2.valid0
#check Stabilizer7Part2.valid1
#print axioms Stabilizer7Part2.valid1
#check Stabilizer7Part2.valid2
#print axioms Stabilizer7Part2.valid2
#check Stabilizer7Part2.count
#print axioms Stabilizer7Part2.count
#check Stabilizer7Part2.sound
#print axioms Stabilizer7Part2.sound
#check Stabilizer7.count
#print axioms Stabilizer7.count
#check Stabilizer7.sound
#print axioms Stabilizer7.sound
#check Stabilizer7.excluded
#print axioms Stabilizer7.excluded
#check Stabilizer8Part0.valid0
#print axioms Stabilizer8Part0.valid0
#check Stabilizer8Part0.valid1
#print axioms Stabilizer8Part0.valid1
#check Stabilizer8Part0.valid2
#print axioms Stabilizer8Part0.valid2
#check Stabilizer8Part0.valid3
#print axioms Stabilizer8Part0.valid3
#check Stabilizer8Part0.valid4
#print axioms Stabilizer8Part0.valid4
#check Stabilizer8Part0.valid5
#print axioms Stabilizer8Part0.valid5
#check Stabilizer8Part0.valid6
#print axioms Stabilizer8Part0.valid6
#check Stabilizer8Part0.valid7
#print axioms Stabilizer8Part0.valid7
#check Stabilizer8Part0.valid8
#print axioms Stabilizer8Part0.valid8
#check Stabilizer8Part0.valid9
#print axioms Stabilizer8Part0.valid9
#check Stabilizer8Part0.valid10
#print axioms Stabilizer8Part0.valid10
#check Stabilizer8Part0.valid11
#print axioms Stabilizer8Part0.valid11
#check Stabilizer8Part0.valid12
#print axioms Stabilizer8Part0.valid12
#check Stabilizer8Part0.count
#print axioms Stabilizer8Part0.count
#check Stabilizer8Part0.sound
#print axioms Stabilizer8Part0.sound
#check Stabilizer8Part1.valid0
#print axioms Stabilizer8Part1.valid0
#check Stabilizer8Part1.valid1
#print axioms Stabilizer8Part1.valid1
#check Stabilizer8Part1.valid2
#print axioms Stabilizer8Part1.valid2
#check Stabilizer8Part1.valid3
#print axioms Stabilizer8Part1.valid3
#check Stabilizer8Part1.valid4
#print axioms Stabilizer8Part1.valid4
#check Stabilizer8Part1.valid5
#print axioms Stabilizer8Part1.valid5
#check Stabilizer8Part1.valid6
#print axioms Stabilizer8Part1.valid6
#check Stabilizer8Part1.valid7
#print axioms Stabilizer8Part1.valid7
#check Stabilizer8Part1.valid8
#print axioms Stabilizer8Part1.valid8
#check Stabilizer8Part1.valid9
#print axioms Stabilizer8Part1.valid9
#check Stabilizer8Part1.valid10
#print axioms Stabilizer8Part1.valid10
#check Stabilizer8Part1.valid11
#print axioms Stabilizer8Part1.valid11
#check Stabilizer8Part1.valid12
#print axioms Stabilizer8Part1.valid12
#check Stabilizer8Part1.count
#print axioms Stabilizer8Part1.count
#check Stabilizer8Part1.sound
#print axioms Stabilizer8Part1.sound
#check Stabilizer8Part2.valid0
#print axioms Stabilizer8Part2.valid0
#check Stabilizer8Part2.valid1
#print axioms Stabilizer8Part2.valid1
#check Stabilizer8Part2.valid2
#print axioms Stabilizer8Part2.valid2
#check Stabilizer8Part2.valid3
#print axioms Stabilizer8Part2.valid3
#check Stabilizer8Part2.valid4
#print axioms Stabilizer8Part2.valid4
#check Stabilizer8Part2.valid5
#print axioms Stabilizer8Part2.valid5
#check Stabilizer8Part2.valid6
#print axioms Stabilizer8Part2.valid6
#check Stabilizer8Part2.valid7
#print axioms Stabilizer8Part2.valid7
#check Stabilizer8Part2.valid8
#print axioms Stabilizer8Part2.valid8
#check Stabilizer8Part2.valid9
#print axioms Stabilizer8Part2.valid9
#check Stabilizer8Part2.valid10
#print axioms Stabilizer8Part2.valid10
#check Stabilizer8Part2.valid11
#print axioms Stabilizer8Part2.valid11
#check Stabilizer8Part2.valid12
#print axioms Stabilizer8Part2.valid12
#check Stabilizer8Part2.count
#print axioms Stabilizer8Part2.count
#check Stabilizer8Part2.sound
#print axioms Stabilizer8Part2.sound
#check Stabilizer8Part3.valid0
#print axioms Stabilizer8Part3.valid0
#check Stabilizer8Part3.valid1
#print axioms Stabilizer8Part3.valid1
#check Stabilizer8Part3.valid2
#print axioms Stabilizer8Part3.valid2
#check Stabilizer8Part3.valid3
#print axioms Stabilizer8Part3.valid3
#check Stabilizer8Part3.valid4
#print axioms Stabilizer8Part3.valid4
#check Stabilizer8Part3.valid5
#print axioms Stabilizer8Part3.valid5
#check Stabilizer8Part3.valid6
#print axioms Stabilizer8Part3.valid6
#check Stabilizer8Part3.valid7
#print axioms Stabilizer8Part3.valid7
#check Stabilizer8Part3.valid8
#print axioms Stabilizer8Part3.valid8
#check Stabilizer8Part3.valid9
#print axioms Stabilizer8Part3.valid9
#check Stabilizer8Part3.valid10
#print axioms Stabilizer8Part3.valid10
#check Stabilizer8Part3.valid11
#print axioms Stabilizer8Part3.valid11
#check Stabilizer8Part3.valid12
#print axioms Stabilizer8Part3.valid12
#check Stabilizer8Part3.count
#print axioms Stabilizer8Part3.count
#check Stabilizer8Part3.sound
#print axioms Stabilizer8Part3.sound
#check Stabilizer8Part4.valid0
#print axioms Stabilizer8Part4.valid0
#check Stabilizer8Part4.valid1
#print axioms Stabilizer8Part4.valid1
#check Stabilizer8Part4.valid2
#print axioms Stabilizer8Part4.valid2
#check Stabilizer8Part4.valid3
#print axioms Stabilizer8Part4.valid3
#check Stabilizer8Part4.valid4
#print axioms Stabilizer8Part4.valid4
#check Stabilizer8Part4.valid5
#print axioms Stabilizer8Part4.valid5
#check Stabilizer8Part4.valid6
#print axioms Stabilizer8Part4.valid6
#check Stabilizer8Part4.valid7
#print axioms Stabilizer8Part4.valid7
#check Stabilizer8Part4.valid8
#print axioms Stabilizer8Part4.valid8
#check Stabilizer8Part4.valid9
#print axioms Stabilizer8Part4.valid9
#check Stabilizer8Part4.valid10
#print axioms Stabilizer8Part4.valid10
#check Stabilizer8Part4.valid11
#print axioms Stabilizer8Part4.valid11
#check Stabilizer8Part4.valid12
#print axioms Stabilizer8Part4.valid12
#check Stabilizer8Part4.count
#print axioms Stabilizer8Part4.count
#check Stabilizer8Part4.sound
#print axioms Stabilizer8Part4.sound
#check Stabilizer8Part5.valid0
#print axioms Stabilizer8Part5.valid0
#check Stabilizer8Part5.valid1
#print axioms Stabilizer8Part5.valid1
#check Stabilizer8Part5.count
#print axioms Stabilizer8Part5.count
#check Stabilizer8Part5.sound
#print axioms Stabilizer8Part5.sound
#check Stabilizer8.count
#print axioms Stabilizer8.count
#check Stabilizer8.sound
#print axioms Stabilizer8.sound
#check Stabilizer8.excluded
#print axioms Stabilizer8.excluded
#check Stabilizer9Part0.valid0
#print axioms Stabilizer9Part0.valid0
#check Stabilizer9Part0.valid1
#print axioms Stabilizer9Part0.valid1
#check Stabilizer9Part0.valid2
#print axioms Stabilizer9Part0.valid2
#check Stabilizer9Part0.valid3
#print axioms Stabilizer9Part0.valid3
#check Stabilizer9Part0.valid4
#print axioms Stabilizer9Part0.valid4
#check Stabilizer9Part0.count
#print axioms Stabilizer9Part0.count
#check Stabilizer9Part0.sound
#print axioms Stabilizer9Part0.sound
#check Stabilizer9.count
#print axioms Stabilizer9.count
#check Stabilizer9.sound
#print axioms Stabilizer9.sound
#check Stabilizer9.excluded
#print axioms Stabilizer9.excluded
#check Short96.counts
#print axioms Short96.counts
#check Short96.distinct
#print axioms Short96.distinct
#check Short96.accounts
#print axioms Short96.accounts
#check Short96.separation
#print axioms Short96.separation
#check Short96.transfer
#print axioms Short96.transfer
#check Short96.separates
#print axioms Short96.separates
#check Checks96.smaller
#print axioms Checks96.smaller
#check Checks96.seven
#print axioms Checks96.seven
#check Checks96.eight
#print axioms Checks96.eight
#check Checks96.minimum
#print axioms Checks96.minimum
#check Checks96.retained
#print axioms Checks96.retained
#check Checks96.nine
#print axioms Checks96.nine
#check Checks96.classification
#print axioms Checks96.classification
