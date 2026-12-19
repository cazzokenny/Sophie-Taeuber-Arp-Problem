import CombinedRows
import StillEight
import SevenFixed
open Pack104 Sparse97 Close105 Filter106

def allData : Actual :=
 CombinedRows.records

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one input")
  let mut stored : Array (Option Entry) := Array.replicate 16597 none
  let mut count := 0
  for (k,r) in allData do
    let some e := r | throw (IO.userError s!"empty record {k}")
    unless k < stored.size && stored[k]?.join.isNone do
      throw (IO.userError s!"invalid or duplicate index {k}")
    stored := stored.set! k (some e)
    count := count+1
  let mut n7 := 0
  for (i,item) in book7 do
    let some e := item | throw (IO.userError s!"short record {i}")
    let some s := stored[i]?.join | throw (IO.userError s!"lookup {i}")
    unless s.ids==e.ids && s.equations==e.equations && s.strict==e.strict &&
        s.projection==e.projection && s.steps==e.steps && s.factors==e.factors do
      throw (IO.userError s!"short table disagreement {i}")
    n7 := n7+1
  unless n7==5422 do throw (IO.userError "short table length")
  IO.println s!"PASS {n7} records in the seven-tile table agree with the main table."
  let f ← IO.FS.Handle.mk file .read
  let mut j := 0
  let mut seen := 0
  let mut absent := 0
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let label::kind::t := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "record header")
    let some w := t.mapM String.toInt? | throw (IO.userError label)
    let some e := parseEntry w | throw (IO.userError label)
    let left := StillEight.mask.testBit j
    match stored[j]?.join with
    | none =>
      if left then absent := absent+1
    | some r =>
      unless !left && r.ids==e.ids && r.equations==e.equations && r.strict==e.strict &&
        r.projection==e.projection do throw (IO.userError s!"equations {j} {label}")
      if kind=="mat" then
        unless r.steps.isEmpty && r.factors.isEmpty do throw (IO.userError label)
      else
        unless r.steps==e.steps && r.factors==e.factors do throw (IO.userError label)
      seen := seen+1
    j := j+1
  unless j==16597 && count==12005 && count==seen && absent==4375 do throw (IO.userError "incomplete readback")
  IO.println s!"PASS {j} archive rows, {seen} matching records, {absent} remaining keys."
