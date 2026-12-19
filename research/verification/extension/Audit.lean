import FaceCycles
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
    if name == `FaceCycles then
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
  unless modules == 1 do throwError "Unexpected module count {modules}"
  for name in facts.axioms ++ rest.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains name do
      throwError "Unexpected dependency on {name}"

#eval inspectHexagonAxioms

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (env.header.moduleNames[i.toNat]!) == `FaceCycles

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




def confirmFaces : CoreM Unit := do
  let env ← getEnv
  let refs ← bodyClosure env `Fan70.extract
  let required := [`Dual69.extract,`Face70.orbit,`Face70.bothFaces,`Face70.unique,
    `Fan70.exactCover,`Fan70.noRepeat,`Fan70.euler,`Fan70.triangleConnected,`Fan70.opening,
    `Fan70.spine,`Fan70.portBound,`Fan70.noPinch,`Fan70.walkAll,`Fan70.links]
  for q in required do
    unless refs.contains q do throwError "Missing proof {q}"
    IO.println s!"Fan70.extract reaches {q}"
  for q in [`Fan70.seven,`Fan70.eight,`Fan70.nine] do
    let visited ← bodyClosure env q
    unless visited.contains `Fan70.extract do throwError "Missing extraction at {q}"
    IO.println s!"{q} reaches Fan70.extract"
#eval confirmFaces

#check Face70.preceding
#print axioms Face70.preceding
#check Face70.six
#print axioms Face70.six
#check Face70.orbit
#print axioms Face70.orbit
#check Face70.endsOf
#print axioms Face70.endsOf
#check Face70.loop
#print axioms Face70.loop
#check Face70.oppositeEnd
#print axioms Face70.oppositeEnd
#check Face70.mark
#print axioms Face70.mark
#check Face70.sameStop
#print axioms Face70.sameStop
#check Face70.unique
#print axioms Face70.unique
#check Face70.portDart
#print axioms Face70.portDart
#check Face70.endpoints
#print axioms Face70.endpoints
#check Face70.bothFaces
#print axioms Face70.bothFaces
#check Face70.twinFaces
#print axioms Face70.twinFaces
#check Fan70.wingOf
#print axioms Fan70.wingOf
#check Fan70.Wing.ends
#print axioms Fan70.Wing.ends
#check Fan70.Wing.ne
#print axioms Fan70.Wing.ne
#check Fan70.Wing.notRev
#print axioms Fan70.Wing.notRev
#check Fan70.fromWing
#print axioms Fan70.fromWing
#check Fan70.uniqueSlice
#print axioms Fan70.uniqueSlice
#check Fan70.uniqueSite
#print axioms Fan70.uniqueSite
#check Fan70.notOuter
#print axioms Fan70.notOuter
#check Fan70.uniqueClaim
#print axioms Fan70.uniqueClaim
#check Fan70.claimOfWing
#print axioms Fan70.claimOfWing
#check Fan70.claimOf
#print axioms Fan70.claimOf
#check Fan70.claimAdj
#print axioms Fan70.claimAdj
#check Fan70.oppositeClaims
#print axioms Fan70.oppositeClaims
#check Fan70.exactCover
#print axioms Fan70.exactCover
#check Fan70.oneRow
#print axioms Fan70.oneRow
#check Fan70.perJunction
#print axioms Fan70.perJunction
#check Fan70.triangleCensus
#print axioms Fan70.triangleCensus
#check Fan70.euler
#print axioms Fan70.euler
#check Fan70.firstSlice
#print axioms Fan70.firstSlice
#check Fan70.uniform
#print axioms Fan70.uniform
#check Fan70.painted
#print axioms Fan70.painted
#check Fan70.acrossTilePair
#print axioms Fan70.acrossTilePair
#check Fan70.crossing
#print axioms Fan70.crossing
#check Fan70.triangleConnected
#print axioms Fan70.triangleConnected
#check Fan70.eachPair
#print axioms Fan70.eachPair
#check Fan70.decrease
#print axioms Fan70.decrease
#check Fan70.reduceOne
#print axioms Fan70.reduceOne
#check Fan70.nonnegative
#print axioms Fan70.nonnegative
#check Fan70.noneLive
#print axioms Fan70.noneLive
#check Fan70.corners
#print axioms Fan70.corners
#check Fan70.exterior
#print axioms Fan70.exterior
#check Fan70.reverseUsed
#print axioms Fan70.reverseUsed
#check Fan70.opening
#print axioms Fan70.opening
#check Fan70.initial
#print axioms Fan70.initial
#check Fan70.repair
#print axioms Fan70.repair
#check Fan70.remove
#print axioms Fan70.remove
#check Fan70.reduceAux
#print axioms Fan70.reduceAux
#check Fan70.spine
#print axioms Fan70.spine
#check Fan70.agreeSide
#print axioms Fan70.agreeSide
#check Fan70.triangleOf
#print axioms Fan70.triangleOf
#check Fan70.constantOnDarts
#print axioms Fan70.constantOnDarts
#check Fan70.hasNeighbor
#print axioms Fan70.hasNeighbor
#check Fan70.subsetLength
#print axioms Fan70.subsetLength
#check Fan70.sizeMono
#print axioms Fan70.sizeMono
#check Fan70.growSize
#print axioms Fan70.growSize
#check Fan70.portBound
#print axioms Fan70.portBound
#check Fan70.splitConsistent
#print axioms Fan70.splitConsistent
#check Fan70.noPinch
#print axioms Fan70.noPinch
#check Fan70.linkConnected
#print axioms Fan70.linkConnected
#check Fan70.joinRing
#print axioms Fan70.joinRing
#check Fan70.march
#print axioms Fan70.march
#check Fan70.retreat
#print axioms Fan70.retreat
#check Fan70.firstUnique
#print axioms Fan70.firstUnique
#check Fan70.lastUnique
#print axioms Fan70.lastUnique
#check Fan70.spinOut
#print axioms Fan70.spinOut
#check Fan70.spinIn
#print axioms Fan70.spinIn
#check Fan70.outIff
#print axioms Fan70.outIff
#check Fan70.inIff
#print axioms Fan70.inIff
#check Fan70.invariant
#print axioms Fan70.invariant
#check Fan70.walkAll
#print axioms Fan70.walkAll
#check Fan70.exit
#print axioms Fan70.exit
#check Fan70.entry
#print axioms Fan70.entry
#check Fan70.notCopies
#print axioms Fan70.notCopies
#check Fan70.third
#print axioms Fan70.third
#check Fan70.noDouble
#print axioms Fan70.noDouble
#check Fan70.oriented
#print axioms Fan70.oriented
#check Fan70.noRepeat
#print axioms Fan70.noRepeat
#check Fan70.links
#print axioms Fan70.links
#check Fan70.complete
#print axioms Fan70.complete
#check Fan70.extract
#print axioms Fan70.extract
#check Fan70.seven
#print axioms Fan70.seven
#check Fan70.eight
#print axioms Fan70.eight
#check Fan70.nine
#print axioms Fan70.nine
