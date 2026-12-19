import Wire
open Search74 Linear78

def main (args : List String) : IO Unit := do
  let [src,path,n0,save] := args | throw (IO.userError "Usage  disks proofs cap survivors")
  let f ← IO.FS.Handle.mk path .read
  let out ← IO.FS.Handle.mk save .write
  let cap := n0.toNat!
  let mut serial := 0
  let mut all := 0
  let mut passed := 0
  let mut noCut := 0
  let mut full := 0
  for line in ← IO.FS.lines src do
    let k::r::ws := line.splitOn " " | throw (IO.userError "short disk")
    let K := k.toNat!
    let R := r.toNat!
    let W := ws.map fun w => w.toList.map fun a => a.toNat-48
    let (a::b::_)::_ := W | throw (IO.userError "no first arc")
    let Y := Search74.fast R K (a,b) W
    let len := (← f.getLine).trimAscii.toString.toNat!
    unless len=Y.length do throw (IO.userError s!"Wrong count for disk {serial}")
    let mut seen := 0
    let mut cut := 0
    let mut ok := 0
    for X in Y do
      let some p := parseProof (← f.getLine) | throw (IO.userError s!"Unreadable certificate {serial}/{seen}")
      if p.isEmpty then
        out.putStrLn s!"{serial} {seen} {String.join (X.reverse.map encodeRow)}"
      else
        unless verify cap R K X p do
          throw (IO.userError s!"Failed check {serial}/{seen} {repr (combine R K X (sites X) p)}")
        if mixedUsed p then cut := cut+1
        ok := ok+1
      seen := seen+1
    IO.println s!"{serial} {K} {R} {len} {ok} {len-ok} {ok-cut} {cut}"
    if ok=len && 0<len then full := full+1
    serial := serial+1
    all := all+len
    passed := passed+ok
    noCut := noCut+ok-cut
  unless (← f.getLine).isEmpty do throw (IO.userError "Extra certificate rows")
  IO.println s!"total {serial} {all} {passed} {all-passed} {noCut} {passed-noCut} {full}"
