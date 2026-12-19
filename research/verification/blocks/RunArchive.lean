import FullRecords
import Residue7
import Residue8
open Pack104 Sparse97

/-- Regression tests for the acceptance predicates. -/
def controls : IO Unit := do
  let b := Pattern3x000.base
  let p := Pattern3x000.hints
  let some s := SquareSet00.data.head? | throw (IO.userError "square missing")
  let some f := Pattern3x000.batch0.head? | throw (IO.userError "map missing")
  let r::rs := p.rules | throw (IO.userError "rule missing")
  let m::ms := p.stages | throw (IO.userError "stage missing")
  unless Pack104.check b p && squareOK s && instanceOK b f && (census [2,3,1]).isSome do
    throw (IO.userError "valid inputs rejected")
  let tests : List (String × Bool) := [
    ("digit bound", Pack104.check b {p with layout := {p.layout with bits := 1}}),
    ("dictionary", Pack104.check b {p with layout := {p.layout with labels := 0}}),
    ("slot collision", Pack104.check b {p with layout := {p.layout with modulus := 1}}),
    ("row source", Pack104.check b {p with initial := []}),
    ("row factor", Pack104.check b {p with rules := {r with factor := 0} :: rs}),
    ("row coefficients", Pack104.check b {p with rules := {r with target := (1,0)} :: rs}),
    ("Horner length", Pack104.check b {p with stages := ms}),
    ("zero denominator", Pack104.check b {p with stages := {m with denominator := 0} :: ms}),
    ("Horner multiplier", Pack104.check b {p with stages := {m with multiplier := m.multiplier+1} :: ms}),
    ("affine substitution", instanceOK b {f with change := []}),
    ("square identity", squareOK {s with factor := s.factor + 1}),
    ("duplicate key", (census [2,3,1,3]).isSome)]
  for (name,accepted) in tests do
    if accepted then throw (IO.userError s!"invalid input accepted at {name}")
  IO.println s!"PASS 4 positive controls, {tests.length} negative controls."

def allData : Actual :=
 FullRecords.records

def main (args : List String) : IO Unit := do
  controls
  let [file] := args | throw (IO.userError "expected one input")
  let mut stored : Array (Option Entry) := Array.replicate 16597 none
  let mut count := 0
  for (k,r) in allData do
    let some e := r | throw (IO.userError s!"empty record {k}")
    unless k < stored.size && stored[k]?.join.isNone do
      throw (IO.userError s!"invalid or duplicate index {k}")
    stored := stored.set! k (some e)
    count := count+1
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
    let left := Residue7.mask.testBit j || Residue8.mask.testBit j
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
  unless j==16597 && count==8533 && count==seen && absent==7847 do throw (IO.userError "incomplete readback")
  IO.println s!"PASS {j} archive rows, {seen} matching records, {absent} remaining keys."
