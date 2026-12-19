import Preferred
open Polygon72 Batch79 Canon92 Mirror95

/-- This census runs as a compiled program. The kernel proof about
arbitrary inputs is independent of this output and the stored counts. -/
def main (args : List String) : IO Unit := do
  let [k0,input,base,folder] := args | throw (IO.userError "Arguments k disks base destination")
  let k := k0.toNat!
  let seeds := readDisks (← IO.FS.readFile input)
  let original := readDisks (← IO.FS.readFile base)
  let mut all : List Disk := []
  for r in [4:k+1] do
    let P := orders r k
    let S := source r k
    let U := compact (S.map (form id))
    let V := secondPass k P U
    let d := indexBy r k P seeds
    let out ← IO.FS.Handle.mk (folder ++ s!"/{k}{r}.keys") .write
    let mut miss := 0
    let ds := V.map (choose r k d)
    for (t,z) in V.zip ds do
      let i := seeds.idxOf z
      if i == seeds.length then miss := miss+1
      out.putStrLn s!"{i} {t}"
    all := all++ds
    IO.println s!"{k} {r} {P.length} {S.length} {U.length} {V.length} {miss}"
  let kept := selected original all
  let picked := kept.map (fun z => original.idxOf z)
  IO.FS.writeFile (folder ++ s!"/base{k}.ids") (String.intercalate " " (picked.map toString) ++ "\n")
  IO.println s!"{k} kept {all.length} {kept.length} {(picked.filter (· == original.length)).length}"
