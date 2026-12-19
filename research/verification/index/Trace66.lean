import Plus.Gate66Result
import Lean.Util.FoldConsts

/- Trace constant references in proof bodies. Follow this edition's modules
and stop at their imports. This audit is separate from kernel checking. -/
open Lean
set_option maxHeartbeats 0

def familyModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "Plus.Gate66"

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

def checkTrace66 : CoreM Unit := do
  let env ← getEnv
  for root in [`Gate66.study0402, `Gate66.study0408, `Gate66.study0518] do
    let s ← bodyClosure env root
    for n in [`Gate66.resolved, `Gate66.clearTable, `Gate66.proofOfTable, `Gate66.noSystem,
              `Gate66.batchSound, `Gate66.encExact, `Gate66.noMod, `Gate66.fixWidth,
              `Gate66.topPositive, `Ring65.conclusion] do
      unless s.contains n do throwError "Missing proof reference {n} from {root}"
    for n in [`Ring65.finiteReduction, `Ring65.Covered, `sorryAx] do
      if s.contains n then throwError "Unexpected reference {n} from {root}"
    let mut stats : Array Nat := #[]
    for (stem,expected) in [("walls",65),("project",65),("sweep",257),("last",8),("height",13)] do
      let mut count := 0
      for n in s do
        if n.getPrefix == `Gate66 && n.toString.startsWith ("Gate66." ++ stem) then
          count := count+1
      unless count == expected do throwError "Unexpected {stem} count {count} for {root}"
      stats := stats.push count
    IO.println s!"{root} walls, projections, sweeps, exception lists, height lemmas {stats}"

#eval checkTrace66
