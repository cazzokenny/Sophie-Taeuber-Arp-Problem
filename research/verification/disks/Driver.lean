import Words
open Screen.Disk Disk71 Polygon72

def main (args : List String) : IO Unit := do
  let [kk,rr,file] := args | throw (IO.userError "Usage  order rim output")
  let k := kk.toNat!
  let r := rr.toNat!
  let raw := gen (r+2*(k-r)-2) r (k-r)
  let sel := raw.filter fun F => enough r k (F.map labels)
  let out ← IO.FS.Handle.mk file .write
  let mut z := 0
  let mut count := 0
  for F in sel do
    let records := coarsen r k F
    for tbl in records do
      out.putStrLn (toString tbl)
    z := z+records.length
    count := count+1
    if count%50=0 then
      IO.eprintln s!"Completed {count} of {sel.length}, {z} outputs"
  IO.println s!"{k} {r} {raw.length} {sel.length} {z}"
