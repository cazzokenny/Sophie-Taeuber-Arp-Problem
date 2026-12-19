import Plus.More67Finish
import Lean.Util.FoldConsts

/- Trace constant references in proof bodies. Follow this edition's modules
and stop at their imports. This audit is separate from kernel checking. -/
open Lean
set_option maxHeartbeats 0

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "Plus.More67"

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


def checkTrace67 : CoreM Unit := do
  let env ← getEnv
  for (root,delay) in [(`More67.maximum,false),(`More67.lastWeight,false),
      (`More67.rationalDelay,true),(`More67.delay15,true),(`More67.noEarlyJunction,true)] do
    let s ← bodyClosure env root
    for n in [`More67.impossible,`More67.oddBase,`More67.evenBase,`More67.table_ok,
        `More67.certified,`More67.Risk.close,`More67.Apex.upper,`More67.trace,
        `More67.reduced_ok,`Gate66.noMod] do
      unless s.contains n do throwError "Missing proof reference {n} from {root}"
    for n in (if delay then [`More67.afterSeven,`More67.clearance,`More67.Full.necessary,
        `More67.rejection,`More67.notNecessary,`More67.visited] else
        [`More67.witness,`More67.upper,`Lattice15.almost,`Count15.oneBound]) do
      unless s.contains n do throwError "Missing proof reference {n} from {root}"
    for n in [`Count15.Cleared,`Count15.criterion,`Count15.noPossible,`sorryAx] do
      if s.contains n then throwError "Unexpected proof reference {n} from {root}"
    let mut stats : Array Nat := #[]
    for (stem,expected) in [("early",75),("cert",153),("computed",24),
        ("check",if delay then 566 else 0),("free",if delay then 144 else 0)] do
      let mut count := 0
      for n in s do
        if n.getPrefix == `More67 && n.toString.startsWith ("More67." ++ stem) then
          if ((n.toString.drop (7+stem.length)).toString.toList.head?.map Char.isDigit).getD false then
            count := count+1
      unless count == expected do throwError "Unexpected {stem} count {count} for {root}"
      stats := stats.push count
    IO.println s!"{root} prefix blocks, prime blocks, band lists, divisor blocks, unrestricted widths {stats}"

  for (root,kind) in [(`More67.Scale.fromJunction,0),(`More67.Scale.alternative,1),
      (`More67.Scale.powerReduction,2)] do
    let refs ← bodyClosure env root
    let common := [`More67.Scale.Route.products,`More67.Scale.Route.width,`More67.Scale.cubic,
      `More67.Scale.scaledRoot,`More67.Scale.Junction.reduce,`More67.Scale.Y.split,
      `More67.Scale.integral,`More67.Scale.bigE,`More67.Scale.two,`More67.Scale.minimum]
    let chord := [`More67.Scale.Section.reduce,`More67.Scale.chooseEnd,`More67.Scale.Retained.chord,
      `More67.Scale.Chord.parts,`More67.Scale.Chord.search,`More67.Scale.Chord.spread]
    let power := [`More67.Scale.Search.noThird,`More67.Scale.largeDivisor,`More67.Scale.cutDivisor]
    let required := common ++ (if kind>0 then chord else []) ++ (if kind>1 then power else [])
    for n in required do
      unless refs.contains n do throwError "Missing arithmetic reference {n} at {root}"
    for n in [`More67.Scale.fromEvent,`More67.Scale.scaleBound,`sorryAx] do
      if refs.contains n then throwError "Unexpected arithmetic reference {n} at {root}"
    IO.println s!"{root} checked arithmetic references {required.length}"

#eval checkTrace67
