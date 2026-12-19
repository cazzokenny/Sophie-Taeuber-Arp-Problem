import TicketKeys
open Filter106
open Batch79 Search74 Chart99 Sparse97 Case101 Check102
namespace Window106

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

def run (mask : Nat) (E : Array Entry) (dir cat fixed sym proofs routing : String) : IO Unit := do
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
    let allowed := fun i => mask.testBit i
    let trimmed := retain (bank E) allowed
    let mut visits := 0
    let mut covered := 0
    let mut complete := 0
    let mut tested := 0
    for (X,p) in (entire z).zip v.toList do
      if let .area _ := p then
        let keys := requests p
        visits := visits + keys.length
        covered := covered + (keys.filter allowed).length
        let ok := single trimmed S.toList A.toList z X p
        unless ok == keys.all allowed do throw (IO.userError s!"unexpected result {idx} {tested}")
        if ok then complete := complete+1
        tested := tested+1
    unless tested == extra do throw (IO.userError "bad count")
    IO.println s!"WINDOW {z.k} {idx} {tested} {complete} {visits} {covered}"
    disks := disks+1
  unless disks>0 && (← f.getLine).isEmpty do throw (IO.userError "bad length")
end Window106

def main (args : List String) : IO Unit := do
  let [sys,dir,cat,fixed,sym,proofs,route,maskFile] := args | throw (IO.userError "eight paths required")
  let some mask := (← IO.FS.readFile maskFile).trimAscii.toString.toNat?
    | throw (IO.userError "invalid mask")
  Window106.run mask (← Window106.load sys) dir cat fixed sym proofs route
