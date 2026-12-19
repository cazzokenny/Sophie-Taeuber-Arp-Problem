import WholeDisk
open Batch79 Search74 Chart99 Sparse97 Case101 Check102
namespace Replay102

def load (f : String) : IO (Array Entry) := do
  let rows ← IO.FS.lines f
  let mut a := #[]
  for line in rows do
    let label::_::t := line.splitOn " " | throw (IO.userError "missing label")
    let some l := t.mapM String.toInt? | throw (IO.userError label)
    let some e := parseEntry l | throw (IO.userError label)
    a := a.push e
  return a

def decodeDisk (s : String) : Option Disk := do
  let k::r::ws := s.splitOn " " | none
  let w::ws' := ws.map (fun w => w.toList.map fun a => a.toNat-48) | none
  let a::b::_ := w | none
  return ⟨← r.toNat?,← k.toNat?,(a,b),w,ws'⟩

def fetch (c : Array String) (i code : String) : IO Table := do
  let some (_::_::words) := c[i.toNat!]?.map (·.splitOn " ") | throw (IO.userError i)
  let some x := table words code | throw (IO.userError code)
  return x

def run (E : Array Entry) (dir cat fixed sym proofs routing : String) : IO Unit := do
  let C ← IO.FS.lines cat
  let mut S := #[]
  for s in ← IO.FS.lines sym do
    let i::_::code::_ := s.splitOn " " | throw (IO.userError "symmetry")
    S := S.push (← fetch C i code)
  let mut A : Array Input := #[]
  for s in ← IO.FS.lines fixed do
    let k::r::i::j::c::_ := s.splitOn " " | throw (IO.userError "fixed")
    let some X := table ((← IO.FS.lines dir)[i.toNat!]!.splitOn " " |>.drop 2) c
      | throw (IO.userError "invalid stored table")
    A := A.push ⟨k.toNat!,r.toNat!,i.toNat!,j.toNat!,X⟩
  let f ← IO.FS.Handle.mk proofs .read
  let route ← IO.FS.Handle.mk routing .read
  let mut disks := 0
  repeat
    let id ← route.getLine
    if id.isEmpty then break
    let idx := id.trimAscii.toString.toNat!
    let some z := decodeDisk C[idx]! | throw (IO.userError "invalid disk")
    let n := (← f.getLine).trimAscii.toString.toNat!
    let mut v : Array Ticket := #[]
    let mut extra := 0
    let mut stored := 0
    for _ in [:n] do
      let some p := parseProof (← f.getLine) | throw (IO.userError "invalid linear proof")
      if p.isEmpty then
        let str := (← route.getLine).trimAscii.toString
        if str=="S" then
          v := v.push .stored
          stored := stored+1
        else
          let some l := (str.splitOn " ").mapM String.toInt? | throw (IO.userError "invalid route")
          v := v.push (.area l)
          extra := extra+1
      else
        v := v.push (.linear p)
    unless catalogOK (bank E) S.toList A.toList [z] [v.toList] do
      throw (IO.userError s!"Failed disk {z.k} {idx}")
    IO.println s!"PASS {z.k} {z.r} {idx} {n} {n-stored-extra} {stored} {extra}"
    disks := disks+1
  unless disks>0 && (← f.getLine).isEmpty do throw (IO.userError "bad length")
end Replay102

def main (args : List String) : IO Unit := do
  let [sys,dir,cat,fixed,sym,proofs,route] := args | throw (IO.userError "seven paths required")
  Replay102.run (← Replay102.load sys) dir cat fixed sym proofs route
