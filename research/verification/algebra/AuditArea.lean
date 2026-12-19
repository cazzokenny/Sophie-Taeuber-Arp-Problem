import Remainder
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
    if #[`FreeForms,`ProjectChart,`OffsetSign,`FixedPoint,`EnvelopeFields,`RatioShape,`DirectionsMod,`PrimeProducts,`SparseArea,`ClearContent,`ReduceRows,`AreaProgram,`HornerRows,`NoAreaRoot,`EquationSet,`ReadSystem,`PointCodes,`TilesToPolys,`AreaLink,`SignTree,`ReadTrace,`TwinTest,`DirectCases,`LocalTable,`UnaryBlock,`UnaryRows0,`UnaryRows1,`UnaryRows2,`UnaryRows3,`Elim00,`Elim01,`Elim02,`Elim03,`Elim04,`Elim05,`Elim06,`Elim07,`Elim08,`UnaryBank,`WholeDisk,`ChartProof00,`ChartProof01,`ChartProof02,`ChartProof03,`ChartProof04,`ChartProof05,`ChartProof06,`ChartProof07,`ChartProof08,`Strict00,`Strict01,`Strict02,`Strict03,`Strict04,`Strict05,`Strict06,`Strict07,`Strict08,`Strict09,`Strict10,`Strict11,`Strict12,`Strict13,`Strict14,`Strict15,`Strict16,`Strict17,`Strict18,`Strict19,`Strict20,`Strict21,`Strict22,`Strict23,`Strict24,`Strict25,`TwinsDone,`Endpoints,`MinimumCheck,`Remainder].contains name then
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
  unless modules == 79 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => #[`FreeForms,`ProjectChart,`OffsetSign,`FixedPoint,`EnvelopeFields,`RatioShape,`DirectionsMod,`PrimeProducts,`SparseArea,`ClearContent,`ReduceRows,`AreaProgram,`HornerRows,`NoAreaRoot,`EquationSet,`ReadSystem,`PointCodes,`TilesToPolys,`AreaLink,`SignTree,`ReadTrace,`TwinTest,`DirectCases,`LocalTable,`UnaryBlock,`UnaryRows0,`UnaryRows1,`UnaryRows2,`UnaryRows3,`Elim00,`Elim01,`Elim02,`Elim03,`Elim04,`Elim05,`Elim06,`Elim07,`Elim08,`UnaryBank,`WholeDisk,`ChartProof00,`ChartProof01,`ChartProof02,`ChartProof03,`ChartProof04,`ChartProof05,`ChartProof06,`ChartProof07,`ChartProof08,`Strict00,`Strict01,`Strict02,`Strict03,`Strict04,`Strict05,`Strict06,`Strict07,`Strict08,`Strict09,`Strict10,`Strict11,`Strict12,`Strict13,`Strict14,`Strict15,`Strict16,`Strict17,`Strict18,`Strict19,`Strict20,`Strict21,`Strict22,`Strict23,`Strict24,`Strict25,`TwinsDone,`Endpoints,`MinimumCheck,`Remainder].contains (env.header.moduleNames[i.toNat]!)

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
#eval followsBody `Unary103.minimum [`Check102.minimum,`Unary103.checked,`Unary103.result,`Unary103.verified,`Unary103.allExtra,`Sparse97.rejectEntry,`Unary103.invariant,`Unary103.pick,`Unary103.UnaryRows0.family0,`Unary103.UnaryRows0.family4,`Unary103.UnaryRows0.family8,`Unary103.UnaryRows0.family12,`Unary103.UnaryRows0.family16,`Unary103.UnaryRows0.family20,`Unary103.UnaryRows0.family24,`Unary103.UnaryRows0.family28,`Unary103.UnaryRows0.verified,`Unary103.UnaryRows1.family1,`Unary103.UnaryRows1.family5,`Unary103.UnaryRows1.family9,`Unary103.UnaryRows1.family13,`Unary103.UnaryRows1.family17,`Unary103.UnaryRows1.family21,`Unary103.UnaryRows1.family25,`Unary103.UnaryRows1.family29,`Unary103.UnaryRows1.verified,`Unary103.UnaryRows2.family2,`Unary103.UnaryRows2.family6,`Unary103.UnaryRows2.family10,`Unary103.UnaryRows2.family14,`Unary103.UnaryRows2.family18,`Unary103.UnaryRows2.family22,`Unary103.UnaryRows2.family26,`Unary103.UnaryRows2.family30,`Unary103.UnaryRows2.verified,`Unary103.UnaryRows3.family3,`Unary103.UnaryRows3.family7,`Unary103.UnaryRows3.family11,`Unary103.UnaryRows3.family15,`Unary103.UnaryRows3.family19,`Unary103.UnaryRows3.family23,`Unary103.UnaryRows3.family27,`Unary103.UnaryRows3.verified,`Unary103.Elim00.verified,`Unary103.Elim01.verified,`Unary103.Elim02.verified,`Unary103.Elim03.verified,`Unary103.Elim04.verified,`Unary103.Elim05.verified,`Unary103.Elim06.verified,`Unary103.Elim07.verified,`Unary103.Elim08.verified]
#eval followsBody `Unary103.pointwise [`Check102.reduced,`Unary103.checked,`Unary103.result]
#eval followsBody `Unary103.distinct [`Unary103.uniqueKeys]
#eval followsBody `Sparse97.exclude [`Sparse97.vanished,`Sparse97.hornerOk,`Sparse97.chainZero,`Sparse97.stepZero,`Sparse97.pairZero,`Sparse97.reduceOk,`Prime98.noZero,`Prime98.safeNonzero,`Prime98.impossible,`Prime98.projective]
#eval followsBody `Sparse97.rejectEntry [`Sparse97.system,`Sparse97.quadVal,`Sparse97.exclude,`Sparse97.affineVal]
#eval followsBody `Chart99.noLeaf [`Chart99.vanishes,`Chart99.positiveValue,`Chart99.geometryValue,`Chart99.encodeValue,`Chart99.exactArea,`Sparse97.exclude]
#eval followsBody `Chart99.reject [`Chart99.walkSound,`Chart99.sign,`Chart99.eliminates,`Chart99.noLeaf,`Chart99.seeds]
#eval followsBody `Lock100.rejected [`Lock100.collision,`Lock100.unique,`Lock100.identify,`Lock100.sameScale,`Lock100.each,`Lock100.coordinate,`Lock100.lowerOk]
#eval followsBody `Check102.fromBoolean [`Check102.minimum,`Check102.bankSafe,`Check102.small,`Check102.blocksOfAll,`Check102.catalogSafe,`Check102.rowSafe,`Check102.itemSafe,`Checks96.minimum,`Case101.ruled,`Chart99.reject,`Batch101.all,`Lock100.rejected,`Batch101.Strict00.verified,`Batch101.Strict01.verified,`Batch101.Strict02.verified,`Batch101.Strict03.verified,`Batch101.Strict04.verified,`Batch101.Strict05.verified,`Batch101.Strict06.verified,`Batch101.Strict07.verified,`Batch101.Strict08.verified,`Batch101.Strict09.verified,`Batch101.Strict10.verified,`Batch101.Strict11.verified,`Batch101.Strict12.verified,`Batch101.Strict13.verified,`Batch101.Strict14.verified,`Batch101.Strict15.verified,`Batch101.Strict16.verified,`Batch101.Strict17.verified,`Batch101.Strict18.verified,`Batch101.Strict19.verified,`Batch101.Strict20.verified,`Batch101.Strict21.verified,`Batch101.Strict22.verified,`Batch101.Strict23.verified,`Batch101.Strict24.verified,`Batch101.Strict25.verified]
#eval followsBody `Check102.reduced [`Check102.pointwise,`Checks96.minimum,`Local102.proved,`Local102.tested,`Local102.sound,`Local102.ready,`Chart99.reject,`Case101.twin,`Case101.cut,`Local102.ChartProof00.verified,`Local102.ChartProof01.verified,`Local102.ChartProof02.verified,`Local102.ChartProof03.verified,`Local102.ChartProof04.verified,`Local102.ChartProof05.verified,`Local102.ChartProof06.verified,`Local102.ChartProof07.verified,`Local102.ChartProof08.verified]
#check Chart99.zeroValue
#print axioms Chart99.zeroValue
#check Chart99.sameValue
#print axioms Chart99.sameValue
#check Chart99.noValue
#print axioms Chart99.noValue
#check Chart99.mixed
#print axioms Chart99.mixed
#check Chart99.pulled
#print axioms Chart99.pulled
#check Chart99.mixZero
#print axioms Chart99.mixZero
#check Chart99.projectValue
#print axioms Chart99.projectValue
#check Chart99.eqnValid
#print axioms Chart99.eqnValid
#check Chart99.smallNormal
#print axioms Chart99.smallNormal
#check Chart99.freeInside
#print axioms Chart99.freeInside
#check Chart99.fill
#print axioms Chart99.fill
#check Chart99.exactForm
#print axioms Chart99.exactForm
#check Chart99.sign
#print axioms Chart99.sign
#check Chart99.eliminates
#print axioms Chart99.eliminates
#check Chart99.strictValid
#print axioms Chart99.strictValid
#check Chart99.seeds
#print axioms Chart99.seeds
#check Lock100.lowerOk
#print axioms Lock100.lowerOk
#check Lock100.coordinate
#print axioms Lock100.coordinate
#check Lock100.homogeneous
#print axioms Lock100.homogeneous
#check Lock100.each
#print axioms Lock100.each
#check Chart99.nonnegative
#print axioms Chart99.nonnegative
#check Chart99.lesser
#print axioms Chart99.lesser
#check Chart99.capValue
#print axioms Chart99.capValue
#check Chart99.activeValue
#print axioms Chart99.activeValue
#check Chart99.tightArea
#print axioms Chart99.tightArea
#check Chart99.exactArea
#print axioms Chart99.exactArea
#check Lock100.mulMin
#print axioms Lock100.mulMin
#check Lock100.mulMax
#print axioms Lock100.mulMax
#check Lock100.scaleTight
#print axioms Lock100.scaleTight
#check Lock100.sameScale
#print axioms Lock100.sameScale
#check Lock100.inject
#print axioms Lock100.inject
#check Lock100.identify
#print axioms Lock100.identify
#check Prime98.scaled
#print axioms Prime98.scaled
#check Prime98.unit
#print axioms Prime98.unit
#check Prime98.vanish
#print axioms Prime98.vanish
#check Prime98.projective
#print axioms Prime98.projective
#check Prime98.impossible
#print axioms Prime98.impossible
#check Prime98.combineVal
#print axioms Prime98.combineVal
#check Prime98.productVal
#print axioms Prime98.productVal
#check Prime98.safeNonzero
#print axioms Prime98.safeNonzero
#check Prime98.noZero
#print axioms Prime98.noZero
#check Sparse97.varValue
#print axioms Sparse97.varValue
#check Sparse97.shiftValue
#print axioms Sparse97.shiftValue
#check Sparse97.scaleValue
#print axioms Sparse97.scaleValue
#check Sparse97.constValue
#print axioms Sparse97.constValue
#check Sparse97.atomValue
#print axioms Sparse97.atomValue
#check Sparse97.appendValue
#print axioms Sparse97.appendValue
#check Sparse97.mergeValue
#print axioms Sparse97.mergeValue
#check Sparse97.addValue
#print axioms Sparse97.addValue
#check Sparse97.timesValue
#print axioms Sparse97.timesValue
#check Sparse97.divides
#print axioms Sparse97.divides
#check Sparse97.castDivide
#print axioms Sparse97.castDivide
#check Sparse97.valDivide
#print axioms Sparse97.valDivide
#check Sparse97.nonzero
#print axioms Sparse97.nonzero
#check Sparse97.trimOk
#print axioms Sparse97.trimOk
#check Sparse97.updateOk
#print axioms Sparse97.updateOk
#check Sparse97.representsZero
#print axioms Sparse97.representsZero
#check Sparse97.found
#print axioms Sparse97.found
#check Sparse97.memberHit
#print axioms Sparse97.memberHit
#check Sparse97.reduceOk
#print axioms Sparse97.reduceOk
#check Sparse97.pairZero
#print axioms Sparse97.pairZero
#check Sparse97.normalZero
#print axioms Sparse97.normalZero
#check Sparse97.fetchZero
#print axioms Sparse97.fetchZero
#check Sparse97.stepZero
#print axioms Sparse97.stepZero
#check Sparse97.runZero
#print axioms Sparse97.runZero
#check Sparse97.chainZero
#print axioms Sparse97.chainZero
#check Sparse97.trimNZ
#print axioms Sparse97.trimNZ
#check Sparse97.updateNZ
#print axioms Sparse97.updateNZ
#check Sparse97.reduceNZ
#print axioms Sparse97.reduceNZ
#check Sparse97.hornerOk
#print axioms Sparse97.hornerOk
#check Sparse97.vanished
#print axioms Sparse97.vanished
#check Sparse97.exclude
#print axioms Sparse97.exclude
#check Sparse97.reject
#print axioms Sparse97.reject
#check Sparse97.joinVal
#print axioms Sparse97.joinVal
#check Sparse97.dotVal
#print axioms Sparse97.dotVal
#check Sparse97.columnsVal
#print axioms Sparse97.columnsVal
#check Sparse97.upperVal
#print axioms Sparse97.upperVal
#check Sparse97.affineVal
#print axioms Sparse97.affineVal
#check Sparse97.quadVal
#print axioms Sparse97.quadVal
#check Sparse97.system
#print axioms Sparse97.system
#check Sparse97.rejectEntry
#print axioms Sparse97.rejectEntry
#check Chart99.restore
#print axioms Chart99.restore
#check Chart99.pointAt
#print axioms Chart99.pointAt
#check Chart99.encodeRest
#print axioms Chart99.encodeRest
#check Chart99.encodeValue
#print axioms Chart99.encodeValue
#check Chart99.positiveValue
#print axioms Chart99.positiveValue
#check Chart99.evalProduct
#print axioms Chart99.evalProduct
#check Chart99.geometryValue
#print axioms Chart99.geometryValue
#check Chart99.vanishes
#print axioms Chart99.vanishes
#check Chart99.noLeaf
#print axioms Chart99.noLeaf
#check Chart99.walkSound
#print axioms Chart99.walkSound
#check Chart99.reject
#print axioms Chart99.reject
#check Lock100.atIndex
#print axioms Lock100.atIndex
#check Lock100.unique
#print axioms Lock100.unique
#check Lock100.collision
#print axioms Lock100.collision
#check Lock100.rejected
#print axioms Lock100.rejected
#check Case101.twin
#print axioms Case101.twin
#check Case101.cut
#print axioms Case101.cut
#check Case101.closedCons
#print axioms Case101.closedCons
#check Case101.ruled
#print axioms Case101.ruled
#check Local102.ready
#print axioms Local102.ready
#check Local102.sound
#print axioms Local102.sound
#check Unary103.pick
#print axioms Unary103.pick
#check Unary103.keep
#print axioms Unary103.keep
#check Unary103.invariant
#print axioms Unary103.invariant
#check Unary103.block
#print axioms Unary103.block
#check Unary103.append
#print axioms Unary103.append
#check Unary103.one
#print axioms Unary103.one
#check Unary103.UnaryRows0.family0
#print axioms Unary103.UnaryRows0.family0
#check Unary103.UnaryRows0.family4
#print axioms Unary103.UnaryRows0.family4
#check Unary103.UnaryRows0.family8
#print axioms Unary103.UnaryRows0.family8
#check Unary103.UnaryRows0.family12
#print axioms Unary103.UnaryRows0.family12
#check Unary103.UnaryRows0.family16
#print axioms Unary103.UnaryRows0.family16
#check Unary103.UnaryRows0.family20
#print axioms Unary103.UnaryRows0.family20
#check Unary103.UnaryRows0.family24
#print axioms Unary103.UnaryRows0.family24
#check Unary103.UnaryRows0.family28
#print axioms Unary103.UnaryRows0.family28
#check Unary103.UnaryRows0.verified
#print axioms Unary103.UnaryRows0.verified
#check Unary103.UnaryRows0.count
#print axioms Unary103.UnaryRows0.count
#check Unary103.UnaryRows1.family1
#print axioms Unary103.UnaryRows1.family1
#check Unary103.UnaryRows1.family5
#print axioms Unary103.UnaryRows1.family5
#check Unary103.UnaryRows1.family9
#print axioms Unary103.UnaryRows1.family9
#check Unary103.UnaryRows1.family13
#print axioms Unary103.UnaryRows1.family13
#check Unary103.UnaryRows1.family17
#print axioms Unary103.UnaryRows1.family17
#check Unary103.UnaryRows1.family21
#print axioms Unary103.UnaryRows1.family21
#check Unary103.UnaryRows1.family25
#print axioms Unary103.UnaryRows1.family25
#check Unary103.UnaryRows1.family29
#print axioms Unary103.UnaryRows1.family29
#check Unary103.UnaryRows1.verified
#print axioms Unary103.UnaryRows1.verified
#check Unary103.UnaryRows1.count
#print axioms Unary103.UnaryRows1.count
#check Unary103.UnaryRows2.family2
#print axioms Unary103.UnaryRows2.family2
#check Unary103.UnaryRows2.family6
#print axioms Unary103.UnaryRows2.family6
#check Unary103.UnaryRows2.family10
#print axioms Unary103.UnaryRows2.family10
#check Unary103.UnaryRows2.family14
#print axioms Unary103.UnaryRows2.family14
#check Unary103.UnaryRows2.family18
#print axioms Unary103.UnaryRows2.family18
#check Unary103.UnaryRows2.family22
#print axioms Unary103.UnaryRows2.family22
#check Unary103.UnaryRows2.family26
#print axioms Unary103.UnaryRows2.family26
#check Unary103.UnaryRows2.family30
#print axioms Unary103.UnaryRows2.family30
#check Unary103.UnaryRows2.verified
#print axioms Unary103.UnaryRows2.verified
#check Unary103.UnaryRows2.count
#print axioms Unary103.UnaryRows2.count
#check Unary103.UnaryRows3.family3
#print axioms Unary103.UnaryRows3.family3
#check Unary103.UnaryRows3.family7
#print axioms Unary103.UnaryRows3.family7
#check Unary103.UnaryRows3.family11
#print axioms Unary103.UnaryRows3.family11
#check Unary103.UnaryRows3.family15
#print axioms Unary103.UnaryRows3.family15
#check Unary103.UnaryRows3.family19
#print axioms Unary103.UnaryRows3.family19
#check Unary103.UnaryRows3.family23
#print axioms Unary103.UnaryRows3.family23
#check Unary103.UnaryRows3.family27
#print axioms Unary103.UnaryRows3.family27
#check Unary103.UnaryRows3.verified
#print axioms Unary103.UnaryRows3.verified
#check Unary103.UnaryRows3.count
#print axioms Unary103.UnaryRows3.count
#check Unary103.Elim00.verified
#print axioms Unary103.Elim00.verified
#check Unary103.Elim01.verified
#print axioms Unary103.Elim01.verified
#check Unary103.Elim02.verified
#print axioms Unary103.Elim02.verified
#check Unary103.Elim03.verified
#print axioms Unary103.Elim03.verified
#check Unary103.Elim04.verified
#print axioms Unary103.Elim04.verified
#check Unary103.Elim05.verified
#print axioms Unary103.Elim05.verified
#check Unary103.Elim06.verified
#print axioms Unary103.Elim06.verified
#check Unary103.Elim07.verified
#print axioms Unary103.Elim07.verified
#check Unary103.Elim08.verified
#print axioms Unary103.Elim08.verified
#check Unary103.allExtra
#print axioms Unary103.allExtra
#check Unary103.size
#print axioms Unary103.size
#check Unary103.verified
#print axioms Unary103.verified
#check Unary103.result
#print axioms Unary103.result
#check Unary103.uniqueKeys
#print axioms Unary103.uniqueKeys
#check Unary103.distinct
#print axioms Unary103.distinct
#check Check102.bankSafe
#print axioms Check102.bankSafe
#check Check102.itemSafe
#print axioms Check102.itemSafe
#check Check102.rowSafe
#print axioms Check102.rowSafe
#check Check102.catalogSafe
#print axioms Check102.catalogSafe
#check Local102.ChartProof00.verified
#print axioms Local102.ChartProof00.verified
#check Local102.ChartProof01.verified
#print axioms Local102.ChartProof01.verified
#check Local102.ChartProof02.verified
#print axioms Local102.ChartProof02.verified
#check Local102.ChartProof03.verified
#print axioms Local102.ChartProof03.verified
#check Local102.ChartProof04.verified
#print axioms Local102.ChartProof04.verified
#check Local102.ChartProof05.verified
#print axioms Local102.ChartProof05.verified
#check Local102.ChartProof06.verified
#print axioms Local102.ChartProof06.verified
#check Local102.ChartProof07.verified
#print axioms Local102.ChartProof07.verified
#check Local102.ChartProof08.verified
#print axioms Local102.ChartProof08.verified
#check Batch101.Strict00.verified
#print axioms Batch101.Strict00.verified
#check Batch101.Strict01.verified
#print axioms Batch101.Strict01.verified
#check Batch101.Strict02.verified
#print axioms Batch101.Strict02.verified
#check Batch101.Strict03.verified
#print axioms Batch101.Strict03.verified
#check Batch101.Strict04.verified
#print axioms Batch101.Strict04.verified
#check Batch101.Strict05.verified
#print axioms Batch101.Strict05.verified
#check Batch101.Strict06.verified
#print axioms Batch101.Strict06.verified
#check Batch101.Strict07.verified
#print axioms Batch101.Strict07.verified
#check Batch101.Strict08.verified
#print axioms Batch101.Strict08.verified
#check Batch101.Strict09.verified
#print axioms Batch101.Strict09.verified
#check Batch101.Strict10.verified
#print axioms Batch101.Strict10.verified
#check Batch101.Strict11.verified
#print axioms Batch101.Strict11.verified
#check Batch101.Strict12.verified
#print axioms Batch101.Strict12.verified
#check Batch101.Strict13.verified
#print axioms Batch101.Strict13.verified
#check Batch101.Strict14.verified
#print axioms Batch101.Strict14.verified
#check Batch101.Strict15.verified
#print axioms Batch101.Strict15.verified
#check Batch101.Strict16.verified
#print axioms Batch101.Strict16.verified
#check Batch101.Strict17.verified
#print axioms Batch101.Strict17.verified
#check Batch101.Strict18.verified
#print axioms Batch101.Strict18.verified
#check Batch101.Strict19.verified
#print axioms Batch101.Strict19.verified
#check Batch101.Strict20.verified
#print axioms Batch101.Strict20.verified
#check Batch101.Strict21.verified
#print axioms Batch101.Strict21.verified
#check Batch101.Strict22.verified
#print axioms Batch101.Strict22.verified
#check Batch101.Strict23.verified
#print axioms Batch101.Strict23.verified
#check Batch101.Strict24.verified
#print axioms Batch101.Strict24.verified
#check Batch101.Strict25.verified
#print axioms Batch101.Strict25.verified
#check Batch101.count
#print axioms Batch101.count
#check Batch101.distinct
#print axioms Batch101.distinct
#check Batch101.all
#print axioms Batch101.all
#check Local102.tested
#print axioms Local102.tested
#check Local102.total
#print axioms Local102.total
#check Local102.distinct
#print axioms Local102.distinct
#check Local102.proved
#print axioms Local102.proved
#check Check102.small
#print axioms Check102.small
#check Check102.seven
#print axioms Check102.seven
#check Check102.eight
#print axioms Check102.eight
#check Check102.blocksOfAll
#print axioms Check102.blocksOfAll
#check Check102.minimum
#print axioms Check102.minimum
#check Check102.fromBoolean
#print axioms Check102.fromBoolean
#check Check102.pointwise
#print axioms Check102.pointwise
#check Check102.reduced
#print axioms Check102.reduced
#check Unary103.checked
#print axioms Unary103.checked
#check Unary103.seven
#print axioms Unary103.seven
#check Unary103.eight
#print axioms Unary103.eight
#check Unary103.minimum
#print axioms Unary103.minimum
#check Unary103.pointwise
#print axioms Unary103.pointwise
