import Patterns
open Search74 Polygon72

def encodeRow (u : Row) : String :=
  String.ofList (u.map (fun p => Char.ofNat (48+p.g.toNat))) ++
  String.ofList (u.map (fun p => Char.ofNat (48+p.d.toNat)))

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "Usage  angle input output")
  let out ← IO.FS.Handle.mk dst .write
  let mut total := 0
  for line in ← IO.FS.lines src do
    let k::r::ws := line.splitOn " " | throw (IO.userError "short line")
    let W := ws.map fun w => w.toList.map fun a => a.toNat-48
    let (a::b::_)::_ := W | throw (IO.userError "no first arc")
    let Y := Search74.fast r.toNat! k.toNat! (a,b) W
    out.putStrLn s!"{Y.length}"
    for z in Y do out.putStrLn (String.join (z.reverse.map encodeRow))
    total := total+Y.length
  IO.println s!"{total}"
