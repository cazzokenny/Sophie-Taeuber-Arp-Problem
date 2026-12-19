import EndChecks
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
    if #[`Words,`BoundaryRecursion,`PolygonEnumeration,`Turning,`Directions,`Patterns,`SearchCompleteness,`IntegerModel,`RecordTransfer,`Reconstruction,`EndChecks].contains name then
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
  unless modules == 11 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => #[`Words,`BoundaryRecursion,`PolygonEnumeration,`Turning,`Directions,`Patterns,`SearchCompleteness,`IntegerModel,`RecordTransfer,`Reconstruction,`EndChecks].contains (env.header.moduleNames[i.toNat]!)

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
#eval followsBody `Polygon72.disks [`Fan70.extract,`Disk71.allStarts,`Disk71.spineVanish,`Disk71.surfaceFull,`Disk71.separate,`Disk71.peel,`Screen.Disk.enumerate,`Polygon72.diskFound,`Polygon72.coverAll,`Polygon72.localDart,`Polygon72.boundaryArc]
#eval followsBody `Turn73.realize [`Polygon72.disks,`Turn73.positiveTurns,`Turn73.boundaryFormula,`Turn73.signedArc,`Turn73.traceBeam,`Turn73.exactRegion,`Turn73.rows,`Screen.rowSmall]
#eval followsBody `Search74.exhaustive [`Turn73.realize,`Search74.menuComplete,`Search74.safePrune,`Search74.safeRay,`Search74.reciprocal,`Search74.origin,`Search74.anyOrder]
#eval followsBody `System75.systems [`Search74.exhaustive,`Search74.fastEq,`System75.readBound,`System75.arcValue,`System75.readRows,`System75.confirmSegment]
#eval followsBody `Transfer76.atMost [`Transfer76.coverage,`Transfer76.save,`Transfer76.placed,`Transfer76.survives,`System75.verified,`System75.readRows,`Search74.exhaustive,`ContactOrder.fromCoverage]
#eval followsBody `Readback.twelve [`Readback.verified42,`Readback.part0,`Readback.part1,`Readback.part2,`Readback.part3,`Readback.part4,`Readback.part5,`Readback.part6,`ContactOrder.liveCount]
#eval followsBody `Rebuild77.nine [`Rebuild77.sufficient,`Rebuild77.actual,`Rebuild77.pieceSound,`Rebuild77.recoverList,`Rebuild77.saturate,`ContactOrder.uniqueInFrame,`Transfer76.save,`ContactOrder.fromCoverage,`Search74.exhaustive]
#eval followsBody `Rebuild77.smallOrders [`Rebuild77.actual,`System75.verified,`System75.readRows]
#eval followsBody `Transfer76.noSmall [`Transfer76.survives,`System75.verified,`Search74.exhaustive]
#check Disk71.connectedBound
#print axioms Disk71.connectedBound
#check Disk71.Current.cutSum
#print axioms Disk71.Current.cutSum
#check Disk71.Current.noBridge
#print axioms Disk71.Current.noBridge
#check Disk71.spineLinked
#print axioms Disk71.spineLinked
#check Disk71.spineVanish
#print axioms Disk71.spineVanish
#check Disk71.edgeRev
#print axioms Disk71.edgeRev
#check Disk71.edgeFlip
#print axioms Disk71.edgeFlip
#check Disk71.edgeRow
#print axioms Disk71.edgeRow
#check Disk71.triCurrent
#print axioms Disk71.triCurrent
#check Disk71.splitFlag
#print axioms Disk71.splitFlag
#check Disk71.triFlag
#print axioms Disk71.triFlag
#check Disk71.useRev
#print axioms Disk71.useRev
#check Disk71.triYes
#print axioms Disk71.triYes
#check Disk71.Current.trim
#print axioms Disk71.Current.trim
#check Disk71.sameFace
#print axioms Disk71.sameFace
#check Disk71.printed
#print axioms Disk71.printed
#check Disk71.afterPop
#print axioms Disk71.afterPop
#check Disk71.peelWeight
#print axioms Disk71.peelWeight
#check Disk71.restoreWeight
#print axioms Disk71.restoreWeight
#check Disk71.fillAux
#print axioms Disk71.fillAux
#check Disk71.surfaceFull
#print axioms Disk71.surfaceFull
#check Disk71.dropFull
#print axioms Disk71.dropFull
#check Disk71.Color.other
#print axioms Disk71.Color.other
#check Disk71.Color.test
#print axioms Disk71.Color.test
#check Disk71.Color.balance
#print axioms Disk71.Color.balance
#check Disk71.pickCount
#print axioms Disk71.pickCount
#check Disk71.Color.full
#print axioms Disk71.Color.full
#check Disk71.netPop
#print axioms Disk71.netPop
#check Disk71.selectValue
#print axioms Disk71.selectValue
#check Disk71.separate
#print axioms Disk71.separate
#check Disk71.rimNil
#print axioms Disk71.rimNil
#check Disk71.chain
#print axioms Disk71.chain
#check Disk71.expose
#print axioms Disk71.expose
#check Disk71.fork
#print axioms Disk71.fork
#check Disk71.edgeEnds
#print axioms Disk71.edgeEnds
#check Disk71.trackEnds
#print axioms Disk71.trackEnds
#check Disk71.rimEnds
#print axioms Disk71.rimEnds
#check Disk71.rimRoot
#print axioms Disk71.rimRoot
#check Disk71.trackSkew
#print axioms Disk71.trackSkew
#check Disk71.trackSum
#print axioms Disk71.trackSum
#check Disk71.rimCurrent
#print axioms Disk71.rimCurrent
#check Disk71.Simple.front
#print axioms Disk71.Simple.front
#check Disk71.Simple.back
#print axioms Disk71.Simple.back
#check Disk71.asLeft
#print axioms Disk71.asLeft
#check Disk71.asRight
#print axioms Disk71.asRight
#check Disk71.Simple.left
#print axioms Disk71.Simple.left
#check Disk71.Simple.right
#print axioms Disk71.Simple.right
#check Disk71.Simple.meet
#print axioms Disk71.Simple.meet
#check Disk71.Simple.disjoint
#print axioms Disk71.Simple.disjoint
#check Disk71.extended
#print axioms Disk71.extended
#check Disk71.Simple.add
#print axioms Disk71.Simple.add
#check Disk71.Domain.exposed
#print axioms Disk71.Domain.exposed
#check Disk71.Domain.empty
#print axioms Disk71.Domain.empty
#check Disk71.Rot.refl
#print axioms Disk71.Rot.refl
#check Disk71.Rot.back
#print axioms Disk71.Rot.back
#check Disk71.Rot.trans
#print axioms Disk71.Rot.trans
#check Disk71.Rot.sums
#print axioms Disk71.Rot.sums
#check Disk71.Rot.edge0
#print axioms Disk71.Rot.edge0
#check Disk71.Rot.edge1
#print axioms Disk71.Rot.edge1
#check Disk71.Rot.edge2
#print axioms Disk71.Rot.edge2
#check Disk71.Rot.member
#print axioms Disk71.Rot.member
#check Disk71.thirdOf
#print axioms Disk71.thirdOf
#check Disk71.takeTop
#print axioms Disk71.takeTop
#check Disk71.Top.inner
#print axioms Disk71.Top.inner
#check Disk71.Top.split
#print axioms Disk71.Top.split
#check Disk71.Reads.vertex
#print axioms Disk71.Reads.vertex
#check Disk71.Reads.includes
#print axioms Disk71.Reads.includes
#check Disk71.Reads.vertices
#print axioms Disk71.Reads.vertices
#check Disk71.Copies.rename
#print axioms Disk71.Copies.rename
#check Disk71.Copies.append
#print axioms Disk71.Copies.append
#check Disk71.Copies.add
#print axioms Disk71.Copies.add
#check Disk71.leftMap
#print axioms Disk71.leftMap
#check Disk71.rightMap
#print axioms Disk71.rightMap
#check Disk71.headLabel
#print axioms Disk71.headLabel
#check Disk71.tailLabel
#print axioms Disk71.tailLabel
#check Disk71.extraLabel
#print axioms Disk71.extraLabel
#check Disk71.middleLabel
#print axioms Disk71.middleLabel
#check Disk71.combined
#print axioms Disk71.combined
#check Disk71.avoids
#print axioms Disk71.avoids
#check Disk71.peelLength
#print axioms Disk71.peelLength
#check Disk71.two
#print axioms Disk71.two
#check Disk71.raiseCert
#print axioms Disk71.raiseCert
#check Disk71.splitCert
#print axioms Disk71.splitCert
#check Disk71.peel
#print axioms Disk71.peel
#check Disk71.prolong
#print axioms Disk71.prolong
#check Disk71.earlier
#print axioms Disk71.earlier
#check Disk71.complement
#print axioms Disk71.complement
#check Disk71.extendRing
#print axioms Disk71.extendRing
#check Disk71.startAt
#print axioms Disk71.startAt
#check Disk71.Order.members
#print axioms Disk71.Order.members
#check Disk71.Order.count
#print axioms Disk71.Order.count
#check Disk71.singleStep
#print axioms Disk71.singleStep
#check Disk71.stepPlus
#print axioms Disk71.stepPlus
#check Disk71.walkSum
#print axioms Disk71.walkSum
#check Disk71.Order.rimValue
#print axioms Disk71.Order.rimValue
#check Disk71.exposedNet
#print axioms Disk71.exposedNet
#check Disk71.beginDomain
#print axioms Disk71.beginDomain
#check Disk71.exactSize
#print axioms Disk71.exactSize
#check Disk71.existsFace
#print axioms Disk71.existsFace
#check Disk71.CoversTiles
#print axioms Disk71.CoversTiles
#check Disk71.numbered
#print axioms Disk71.numbered
#check Disk71.allStarts
#print axioms Disk71.allStarts
#check Polygon72.extend
#print axioms Polygon72.extend
#check Polygon72.past
#print axioms Polygon72.past
#check Polygon72.future
#print axioms Polygon72.future
#check Polygon72.inWay
#print axioms Polygon72.inWay
#check Polygon72.pairMembers
#print axioms Polygon72.pairMembers
#check Polygon72.extendLoop
#print axioms Polygon72.extendLoop
#check Polygon72.ringAt
#print axioms Polygon72.ringAt
#check Polygon72.Wheel.members
#print axioms Polygon72.Wheel.members
#check Polygon72.Wheel.length
#print axioms Polygon72.Wheel.length
#check Polygon72.Wheel.stepsIff
#print axioms Polygon72.Wheel.stepsIff
#check Polygon72.tailPairs
#print axioms Polygon72.tailPairs
#check Polygon72.Wheel.slice
#print axioms Polygon72.Wheel.slice
#check Polygon72.lookup
#print axioms Polygon72.lookup
#check Polygon72.number
#print axioms Polygon72.number
#check Polygon72.inj
#print axioms Polygon72.inj
#check Polygon72.mapNodup
#print axioms Polygon72.mapNodup
#check Polygon72.keyTurn
#print axioms Polygon72.keyTurn
#check Polygon72.keySpin
#print axioms Polygon72.keySpin
#check Polygon72.sameKey
#print axioms Polygon72.sameKey
#check Polygon72.keyContains
#print axioms Polygon72.keyContains
#check Polygon72.readKey
#print axioms Polygon72.readKey
#check Polygon72.keyTwice
#print axioms Polygon72.keyTwice
#check Polygon72.normalizeKeys
#print axioms Polygon72.normalizeKeys
#check Polygon72.normalizeMem
#print axioms Polygon72.normalizeMem
#check Polygon72.normalizePerm
#print axioms Polygon72.normalizePerm
#check Polygon72.validIff
#print axioms Polygon72.validIff
#check Polygon72.reachOK
#print axioms Polygon72.reachOK
#check Polygon72.fanToList
#print axioms Polygon72.fanToList
#check Polygon72.buildOption
#print axioms Polygon72.buildOption
#check Polygon72.pairsMap
#print axioms Polygon72.pairsMap
#check Polygon72.spellingKeys
#print axioms Polygon72.spellingKeys
#check Polygon72.spellingMember
#print axioms Polygon72.spellingMember
#check Polygon72.tokenReads
#print axioms Polygon72.tokenReads
#check Polygon72.tokenOn
#print axioms Polygon72.tokenOn
#check Polygon72.tokenDistinct
#print axioms Polygon72.tokenDistinct
#check Polygon72.buildMap
#print axioms Polygon72.buildMap
#check Polygon72.firstSet
#print axioms Polygon72.firstSet
#check Polygon72.available
#print axioms Polygon72.available
#check Polygon72.containsPoint
#print axioms Polygon72.containsPoint
#check Polygon72.nonemptyKeys
#print axioms Polygon72.nonemptyKeys
#check Polygon72.siteBound
#print axioms Polygon72.siteBound
#check Polygon72.incCount
#print axioms Polygon72.incCount
#check Polygon72.enoughIff
#print axioms Polygon72.enoughIff
#check Polygon72.splitInc
#print axioms Polygon72.splitInc
#check Polygon72.incMap
#print axioms Polygon72.incMap
#check Polygon72.innerSites
#print axioms Polygon72.innerSites
#check Polygon72.siteCount
#print axioms Polygon72.siteCount
#check Polygon72.upper
#print axioms Polygon72.upper
#check Polygon72.inners
#print axioms Polygon72.inners
#check Polygon72.addSum
#print axioms Polygon72.addSum
#check Polygon72.enoughNow
#print axioms Polygon72.enoughNow
#check Polygon72.enoughFirst
#print axioms Polygon72.enoughFirst
#check Polygon72.nextSet
#print axioms Polygon72.nextSet
#check Polygon72.reorder
#print axioms Polygon72.reorder
#check Polygon72.reroute
#print axioms Polygon72.reroute
#check Polygon72.coverAll
#print axioms Polygon72.coverAll
#check Polygon72.diskFound
#print axioms Polygon72.diskFound
#check Polygon72.triangleArcs
#print axioms Polygon72.triangleArcs
#check Polygon72.turnArcs
#print axioms Polygon72.turnArcs
#check Polygon72.cyclePath
#print axioms Polygon72.cyclePath
#check Polygon72.spellingAround
#print axioms Polygon72.spellingAround
#check Polygon72.localDart
#print axioms Polygon72.localDart
#check Polygon72.localSize
#print axioms Polygon72.localSize
#check Polygon72.tailStep
#print axioms Polygon72.tailStep
#check Polygon72.stepIn
#print axioms Polygon72.stepIn
#check Polygon72.stepIff
#print axioms Polygon72.stepIff
#check Polygon72.rangeStep
#print axioms Polygon72.rangeStep
#check Polygon72.rimArc
#print axioms Polygon72.rimArc
#check Polygon72.boundaryNames
#print axioms Polygon72.boundaryNames
#check Polygon72.boundaryArc
#print axioms Polygon72.boundaryArc
#check Polygon72.flipSign
#print axioms Polygon72.flipSign
#check Polygon72.compatible
#print axioms Polygon72.compatible
#check Polygon72.chartAt
#print axioms Polygon72.chartAt
#check Polygon72.allDisks
#print axioms Polygon72.allDisks
#check Polygon72.disks
#print axioms Polygon72.disks
#check Polygon72.seven
#print axioms Polygon72.seven
#check Polygon72.eight
#print axioms Polygon72.eight
#check Polygon72.nine
#print axioms Polygon72.nine
#check Turn73.startSpin
#print axioms Turn73.startSpin
#check Turn73.spinEq
#print axioms Turn73.spinEq
#check Turn73.sameTot
#print axioms Turn73.sameTot
#check Turn73.gapSpin
#print axioms Turn73.gapSpin
#check Turn73.bendSpin
#print axioms Turn73.bendSpin
#check Turn73.baseEntry
#print axioms Turn73.baseEntry
#check Turn73.eastGap
#print axioms Turn73.eastGap
#check Turn73.eastBend
#print axioms Turn73.eastBend
#check Turn73.east
#print axioms Turn73.east
#check Turn73.allDirs
#print axioms Turn73.allDirs
#check Turn73.arcSpin
#print axioms Turn73.arcSpin
#check Turn73.atSide
#print axioms Turn73.atSide
#check Turn73.noDeep
#print axioms Turn73.noDeep
#check Turn73.sectorAt
#print axioms Turn73.sectorAt
#check Turn73.aroundSix
#print axioms Turn73.aroundSix
#check Turn73.supportPoint
#print axioms Turn73.supportPoint
#check Turn73.sharpPoint
#print axioms Turn73.sharpPoint
#check Turn73.exitAtPoint
#print axioms Turn73.exitAtPoint
#check Turn73.cutFront
#print axioms Turn73.cutFront
#check Turn73.cutBack
#print axioms Turn73.cutBack
#check Turn73.stops
#print axioms Turn73.stops
#check Turn73.flat
#print axioms Turn73.flat
#check Turn73.vertexNode
#print axioms Turn73.vertexNode
#check Turn73.totalEq
#print axioms Turn73.totalEq
#check Turn73.innerSix
#print axioms Turn73.innerSix
#check Turn73.borderFour
#print axioms Turn73.borderFour
#check Turn73.positiveTurns
#print axioms Turn73.positiveTurns
#check Turn73.away
#print axioms Turn73.away
#check Turn73.turnBound
#print axioms Turn73.turnBound
#check Turn73.lengthEq
#print axioms Turn73.lengthEq
#check Turn73.leSupport
#print axioms Turn73.leSupport
#check Turn73.nonneg
#print axioms Turn73.nonneg
#check Turn73.skipped
#print axioms Turn73.skipped
#check Turn73.pnext
#print axioms Turn73.pnext
#check Turn73.nprev
#print axioms Turn73.nprev
#check Turn73.wall
#print axioms Turn73.wall
#check Turn73.tight
#print axioms Turn73.tight
#check Turn73.inward
#print axioms Turn73.inward
#check Turn73.outgoing
#print axioms Turn73.outgoing
#check Turn73.marked
#print axioms Turn73.marked
#check Turn73.endMarked
#print axioms Turn73.endMarked
#check Turn73.regularPair
#print axioms Turn73.regularPair
#check Turn73.shortPair
#print axioms Turn73.shortPair
#check Turn73.direct
#print axioms Turn73.direct
#check Turn73.through
#print axioms Turn73.through
#check Turn73.balance
#print axioms Turn73.balance
#check Turn73.summed
#print axioms Turn73.summed
#check Turn73.arcNonneg
#print axioms Turn73.arcNonneg
#check Turn73.sideBalance
#print axioms Turn73.sideBalance
#check Turn73.onlyOne
#print axioms Turn73.onlyOne
#check Turn73.factor
#print axioms Turn73.factor
#check Turn73.budget
#print axioms Turn73.budget
#check Turn73.perimeter
#print axioms Turn73.perimeter
#check Turn73.uniqueIn
#print axioms Turn73.uniqueIn
#check Turn73.uniqueOut
#print axioms Turn73.uniqueOut
#check Turn73.finish
#print axioms Turn73.finish
#check Turn73.boundaryFormula
#print axioms Turn73.boundaryFormula
#check Turn73.codeRange
#print axioms Turn73.codeRange
#check Turn73.codeOpposite
#print axioms Turn73.codeOpposite
#check Turn73.reflectOpposite
#print axioms Turn73.reflectOpposite
#check Turn73.codeSpan
#print axioms Turn73.codeSpan
#check Turn73.line
#print axioms Turn73.line
#check Turn73.maxCoord
#print axioms Turn73.maxCoord
#check Turn73.increasing
#print axioms Turn73.increasing
#check Turn73.reverses
#print axioms Turn73.reverses
#check Turn73.crosses
#print axioms Turn73.crosses
#check Turn73.interpolate
#print axioms Turn73.interpolate
#check Turn73.between
#print axioms Turn73.between
#check Turn73.beyond
#print axioms Turn73.beyond
#check Turn73.firstLeg
#print axioms Turn73.firstLeg
#check Turn73.traceBeam
#print axioms Turn73.traceBeam
#check Turn73.uncluttered
#print axioms Turn73.uncluttered
#check Turn73.chooseDirs
#print axioms Turn73.chooseDirs
#check Turn73.stepAngle
#print axioms Turn73.stepAngle
#check Turn73.boundarySite
#print axioms Turn73.boundarySite
#check Turn73.signedArc
#print axioms Turn73.signedArc
#check Turn73.headOuter
#print axioms Turn73.headOuter
#check Turn73.revRight
#print axioms Turn73.revRight
#check Turn73.writePositive
#print axioms Turn73.writePositive
#check Turn73.supports
#print axioms Turn73.supports
#check Turn73.exactRegion
#print axioms Turn73.exactRegion
#check Turn73.tileArea
#print axioms Turn73.tileArea
#check Turn73.tileSides
#print axioms Turn73.tileSides
#check Turn73.monotoneSix
#print axioms Turn73.monotoneSix
#check Turn73.unitScale
#print axioms Turn73.unitScale
#check Turn73.unitArea
#print axioms Turn73.unitArea
#check Turn73.rows
#print axioms Turn73.rows
#check Turn73.modelOf
#print axioms Turn73.modelOf
#check Turn73.realize
#print axioms Turn73.realize
#check Search74.cacheEq
#print axioms Search74.cacheEq
#check Search74.fastEq
#print axioms Search74.fastEq
#check Search74.readPos
#print axioms Search74.readPos
#check Search74.needed
#print axioms Search74.needed
#check Search74.headMap
#print axioms Search74.headMap
#check Search74.firsts
#print axioms Search74.firsts
#check Search74.appendLast
#print axioms Search74.appendLast
#check Search74.edgeIff
#print axioms Search74.edgeIff
#check Search74.edgeLabels
#print axioms Search74.edgeLabels
#check Search74.decodePoint
#print axioms Search74.decodePoint
#check Search74.decodeArrow
#print axioms Search74.decodeArrow
#check Search74.decodePick
#print axioms Search74.decodePick
#check Search74.mapSum
#print axioms Search74.mapSum
#check Search74.pointSum
#print axioms Search74.pointSum
#check Search74.notPresent
#print axioms Search74.notPresent
#check Search74.wordSix
#print axioms Search74.wordSix
#check Search74.chargeAt
#print axioms Search74.chargeAt
#check Search74.turnAt
#print axioms Search74.turnAt
#check Search74.axisIff
#print axioms Search74.axisIff
#check Search74.moveIff
#print axioms Search74.moveIff
#check Search74.shiftExists
#print axioms Search74.shiftExists
#check Search74.shifted
#print axioms Search74.shifted
#check Search74.runLegs
#print axioms Search74.runLegs
#check Search74.menuComplete
#print axioms Search74.menuComplete
#check Search74.splitTotal
#print axioms Search74.splitTotal
#check Search74.unpaid
#print axioms Search74.unpaid
#check Search74.paid
#print axioms Search74.paid
#check Search74.safePrune
#print axioms Search74.safePrune
#check Search74.pass
#print axioms Search74.pass
#check Search74.shiftedOpp
#print axioms Search74.shiftedOpp
#check Search74.shiftedTwo
#print axioms Search74.shiftedTwo
#check Search74.shiftedFour
#print axioms Search74.shiftedFour
#check Search74.shiftInj
#print axioms Search74.shiftInj
#check Search74.coversAxes
#print axioms Search74.coversAxes
#check Search74.mate
#print axioms Search74.mate
#check Search74.reciprocal
#print axioms Search74.reciprocal
#check Search74.origin
#print axioms Search74.origin
#check Search74.toTrace
#print axioms Search74.toTrace
#check Search74.safeRay
#print axioms Search74.safeRay
#check Search74.filtered
#print axioms Search74.filtered
#check Search74.sweepComplete
#print axioms Search74.sweepComplete
#check Search74.anyOrder
#print axioms Search74.anyOrder
#check Search74.exhaustive
#print axioms Search74.exhaustive
#check Search74.seven
#print axioms Search74.seven
#check Search74.eight
#print axioms Search74.eight
#check Search74.nine
#print axioms Search74.nine
#check System75.norm
#print axioms System75.norm
#check System75.shiftPrev
#print axioms System75.shiftPrev
#check System75.tables
#print axioms System75.tables
#check System75.unpack
#print axioms System75.unpack
#check System75.recordArrow
#print axioms System75.recordArrow
#check System75.present
#print axioms System75.present
#check System75.readBound
#print axioms System75.readBound
#check System75.confirmSegment
#print axioms System75.confirmSegment
#check System75.readDisp
#print axioms System75.readDisp
#check System75.previous
#print axioms System75.previous
#check System75.arcValue
#print axioms System75.arcValue
#check System75.verified
#print axioms System75.verified
#check System75.forwardRows
#print axioms System75.forwardRows
#check System75.transport
#print axioms System75.transport
#check System75.readRows
#print axioms System75.readRows
#check System75.systems
#print axioms System75.systems
#check System75.obstruction
#print axioms System75.obstruction
#check Transfer76.levelStep
#print axioms Transfer76.levelStep
#check Transfer76.levelSteps
#print axioms Transfer76.levelSteps
#check Transfer76.levelPull
#print axioms Transfer76.levelPull
#check Transfer76.pullOpp
#print axioms Transfer76.pullOpp
#check Transfer76.same
#print axioms Transfer76.same
#check Transfer76.matchesAxis
#print axioms Transfer76.matchesAxis
#check Transfer76.placed
#print axioms Transfer76.placed
#check Transfer76.arranged
#print axioms Transfer76.arranged
#check Transfer76.sampleAt
#print axioms Transfer76.sampleAt
#check Transfer76.save
#print axioms Transfer76.save
#check Transfer76.reorderMap
#print axioms Transfer76.reorderMap
#check Transfer76.survives
#print axioms Transfer76.survives
#check Transfer76.noSmall
#print axioms Transfer76.noSmall
#check Transfer76.coverage
#print axioms Transfer76.coverage
#check Transfer76.atMost
#print axioms Transfer76.atMost
#check Rebuild77.clipping
#print axioms Rebuild77.clipping
#check Rebuild77.inverseTurns
#print axioms Rebuild77.inverseTurns
#check Rebuild77.saturate
#print axioms Rebuild77.saturate
#check Rebuild77.sharpBound
#print axioms Rebuild77.sharpBound
#check Rebuild77.oneMore
#print axioms Rebuild77.oneMore
#check Rebuild77.sameBox
#print axioms Rebuild77.sameBox
#check Rebuild77.decodeOne
#print axioms Rebuild77.decodeOne
#check Rebuild77.recoverList
#print axioms Rebuild77.recoverList
#check Rebuild77.pieceSound
#print axioms Rebuild77.pieceSound
#check Rebuild77.bounded
#print axioms Rebuild77.bounded
#check Rebuild77.forget
#print axioms Rebuild77.forget
#check Rebuild77.actual
#print axioms Rebuild77.actual
#check Rebuild77.smallOrders
#print axioms Rebuild77.smallOrders
#check Rebuild77.sufficient
#print axioms Rebuild77.sufficient
#check Rebuild77.nine
#print axioms Rebuild77.nine
#check Readback.part0
#print axioms Readback.part0
#check Readback.part1
#print axioms Readback.part1
#check Readback.part2
#print axioms Readback.part2
#check Readback.part3
#print axioms Readback.part3
#check Readback.part4
#print axioms Readback.part4
#check Readback.part5
#print axioms Readback.part5
#check Readback.part6
#print axioms Readback.part6
#check Readback.verified42
#print axioms Readback.verified42
#check Readback.twelve
#print axioms Readback.twelve
