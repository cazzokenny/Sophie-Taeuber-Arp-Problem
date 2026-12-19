import Plus.Work69Final
import Lean.Util.FoldConsts

/- Trace constant references in proof bodies. Follow this edition's modules
and stop at their imports. This audit is separate from kernel checking. -/
open Lean
set_option maxHeartbeats 0

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "Plus.Work69"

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



def checkTrace69 : CoreM Unit := do
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (`Dual69.seven, [`Dual69.extract]),
    (`Dual69.eight, [`Dual69.extract]),
    (`Dual69.nine, [`Dual69.extract]),
    (`Floor69.connectedAtlas,[`Floor69.count,`Floor69.noPath,`Crown69.onlyTree]),
    (`Floor69.noPath,[`Branch69.noDouble,`Branch69.noTriple]),
    (`Crown69.onlyTree,[`Crown69.checkedAll,`Crown69.noRing,`Floor69.bulk]),
    (`Dual69.cycle,[`Dual69.oneLaunch,`Dual69.conserve]),
    (`Dual69.extract,[`Floor69.connectedAtlas,`Floor69.noPath,`Crown69.onlyTree,`Crown69.checkedAll,
      `Branch69.noTriple,`Branch69.noDouble,`Rim69.fourSpokes,`Dual69.cycle,`Dual69.oneSegment,
      `Dual69.connected,`Dual69.degreeSides,`Dual69.sectors,`Dual69.fanCount,`Dual69.augCount])]
  for (root,required) in checks do
    let refs ← bodyClosure env root
    for n in required do
      unless refs.contains n do throwError "Missing reference {n} at {root}"
    if refs.contains `sorryAx then throwError "Unexpected reference at {root}"
    IO.println s!"{root} reached {required.length} selected declarations"
    if root == `Dual69.extract then
      for (p,num) in [("Branch69.dropY",20),("Branch69.dropZ",42),("Crown69.clear",68)] do
        let mut count : Nat := 0
        for n in refs do
          if n.toString.startsWith p && !(n.toString.contains "._") then count := count+1
        unless count == num do throwError "Counted {count} at {p}"
        IO.println s!"Dual69.extract reached {count} proofs under {p}"

#eval checkTrace69
