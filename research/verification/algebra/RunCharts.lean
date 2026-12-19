import ReadTrace
open Sparse97 Chart99
namespace Crossing

def readDB (f : String) : IO (Array Entry) := do
  let rows ← IO.FS.lines f
  let mut a := #[]
  for line in rows do
    let label::_::t := line.splitOn " " | throw (IO.userError "missing label")
    let some l := t.mapM String.toInt? | throw (IO.userError label)
    let some e := parseEntry l | throw (IO.userError label)
    a := a.push e
  return a

def reason (B : DB) (X : Search74.Table) (r k : Nat) (d : MapData) :
    Tree → List Linear78.Form → String
 | .leaf a,L =>
   match B a.key with
   | none => "no-key"
   | some e =>
     if !permutation e.ids then "permutation"
     else if !(a.faces.all (testFace X d L k)) then
       s!"face {repr (a.faces.find? (fun f => !testFace X d L k f))}"
     else if a.faces.map (equation X d e.ids k) != e.P then
        let i := ((a.faces.map (equation X d e.ids k)).zip e.P).findIdx (fun t => t.1 != t.2)
        s!"equation {i}, key {a.key}"
     else if link B X k d L a then "" else "strict"
 | .forced j b t,L =>
   if force X r k d (project d j) b then reason B X r k d t (project d j::L)
   else s!"sign {repr j}"
 | .split j a b,L =>
   let l := reason B X r k d a (Linear78.times (-1) (project d j)::L)
   if l.isEmpty then reason B X r k d b (project d j::L) else l
 | .cut _,_ => "cut"

def go (file : String) (D : Array Entry) (catalog : Array String) : IO Unit := do
  let B := fun j => D[j]?
  let f ← IO.FS.Handle.mk file .read
  let mut ok := 0
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let k::r::i::j::c::u::tail0 := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "record header")
    let label := s!"{k} {r} {i} {j} {c} {u}"
    let some (k'::r'::ws) := (catalog[i.toNat!]? |>.map (·.splitOn " "))
      | throw (IO.userError label)
    unless k==k' && r==r' do throw (IO.userError label)
    let some X := table ws c | throw (IO.userError s!"Bad table {label}")
    let some l := tail0.mapM String.toInt? | throw (IO.userError label)
    let some (d,t) := decodeTrace l | throw (IO.userError s!"Bad proof {label}")
    unless accepts B X r.toNat! k.toNat! d t do
      let msg := if !valid X d then "matrix"
        else reason B X r.toNat! k.toNat! d t (strict d X ++ weak d X r.toNat!)
      throw (IO.userError s!"Failed {label} at {msg}")
    IO.println label
    ok := ok+1
  if ok==0 then throw (IO.userError "empty input")
end Crossing

def main (args : List String) : IO Unit := do
  let systems::catalog::(first::more) := args | throw (IO.userError "system file, disk list and trace file required")
  let D ← Crossing.readDB systems
  let C ← IO.FS.lines catalog
  for input in first::more do Crossing.go input D C
