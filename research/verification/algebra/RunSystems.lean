import ReadSystem
open Sparse97

def main (args : List String) : IO Unit := do
  let [src] := args | throw (IO.userError "one input file required")
  let h ← IO.FS.Handle.mk src .read
  let mut checked := 0
  let mut failed := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let label::kind::t := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "missing label")
    let some l := t.mapM String.toInt? | throw (IO.userError label)
    let some e := parseEntry l | throw (IO.userError label)
    if !e.accept then
      IO.println s!"FAIL {label} {kind}"
      failed := failed+1
    else
      checked := checked+1
      IO.println s!"PASS {label} {kind}"
  if failed != 0 || checked==0 then
    throw (IO.userError s!"Failures {failed}, checked {checked}")
