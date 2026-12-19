import Filters
open Polygon72 Search74 Batch79 Rename79 Screening85

def asDisk (l : String) : IO Disk := do
  let k::r::w::ws := l.splitOn " " | throw (IO.userError "empty disk")
  let decode (s : String) := s.toList.map fun v => v.toNat-48
  let u := decode w
  let i::j::_ := u | throw (IO.userError "bad first side")
  return ⟨r.toNat!,k.toNat!,(i,j),u,ws.map decode⟩

def main (args : List String) : IO Unit := do
  let [root0,src0,k0] := args | throw (IO.userError "Usage  plan directory, labelled directory, k")
  let k := k0.toNat!
  let data ← IO.FS.lines (root0 ++ "/all" ++ k0 ++ ".txt")
  let D ← data.mapM asDisk
  for r in [4:k+1] do
    let path := s!"{k}{r}.txt"
    let labels ← IO.FS.lines (src0 ++ "/" ++ path)
    let rows ← IO.FS.lines (root0 ++ "/plan" ++ path)
    unless labels.size=rows.size do throw (IO.userError "incomplete witness list")
    let mut kept := 0
    let mut i := 0
    for l in labels, s in rows do
      let A := (l.splitOn "], [").map fun x =>
        (((x.replace "[" "").replace "]" "").splitOn ", ").map String.toNat!
      let u::j::π := (s.splitOn " ").map String.toNat! | throw (IO.userError "bad witness")
      let some z := D[j]? | throw (IO.userError "bad representative")
      unless Represents r k A z π do throw (IO.userError s!"bad transport {r} {i}")
      let b := useDisk r k A
      unless u=(if b then 1 else 0) do throw (IO.userError s!"bad filter {r} {i}")
      if b then kept := kept+1
      i := i+1
    IO.println s!"{k} {r} {labels.size} {kept}"
