import Plus.Step68Final
import Lean.Util.FoldConsts

/- Trace constant references in proof bodies. Follow this edition's modules
and stop at their imports. This audit is separate from kernel checking. -/
open Lean
set_option maxHeartbeats 0

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "Plus.Step68"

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



def checkTrace68 : CoreM Unit := do
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (`Cut68.straightening,[`Cut68.selected,`Cut68.fromAreas,`Cut68.pack,`Cut68.fixed,
      `Cut68.conserve,`Cut68.coverPoint,`Cut68.uniquePoint,`Cut68.ordering]),
    (`Atoms68.minimumCuts,[`Atoms68.rules,`Atoms68.cutRules,`Atoms68.noTriple,
      `Atoms68.decompose,`Atoms68.receivesHull,`Atoms68.receivesAtom,`Atoms68.connected,`Atoms68.classification]),
    (`Grid68.projectionCensus,[`Grid68.allRecords,`Grid68.verified,`Grid68.merge,
      `Grid68.gridCover,`Grid68.allCells]),
    (`Twin68.fourteen,[`Twin68.fromRows,`Twin68.reduce,`Twin68.order11,`Twin68.order61]),
    (`Trace68.pathLength,[`Trace68.denominator,`Trace68.denominatorPower,`Trace68.traceAt,`Trace68.coprime]),
    (`Chain68.System.noHeight,[`Chain68.countShapes,`Chain68.counts,`Chain68.Shape.determine,
      `Chain68.identify,`Chain68.System.agree]),
    (`Exchange68.fromProgressions,[`Exchange68.pick,`Exchange68.weighted,`Exchange68.aggregate,`Exchange68.exponent]),
    (`Height68.height,[`Height68.primitive,`Height68.cramer,`Height68.minor,`Height68.scale])]
  for (root,required) in checks do
    let refs ← bodyClosure env root
    for n in required do
      unless refs.contains n do throwError "Missing reference {n} at {root}"
    if refs.contains `sorryAx then throwError "Unexpected reference at {root}"
    IO.println s!"{root} reached {required.length} selected declarations"
    if root == `Grid68.projectionCensus then
      let mut count : Nat := 0
      for n in refs do
        if n.toString.startsWith "Grid68.read" && n.toString.length == 14 then
          count := count+1
      unless count == 137 do throwError "Read back {count} batches"
      IO.println s!"Projection census uses all {count} batch proofs"

#eval checkTrace68
