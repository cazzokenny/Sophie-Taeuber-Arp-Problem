import Wire
open Search74 Linear78 Window80

def readItems : Nat → List Int → Option (Proof × List Int)
  | 0,xs => some ([],xs)
  | _+1,[] => none
  | n+1,w::xs => do
    let (j,l) ← oneStep w xs
    if w≤0 then
      match j with
      | .equation .. => pure ()
      | _ => failure
    let (p,t) ← readItems n l
    return ((w.natAbs,j)::p,t)

def readProof : List Int → Option (Proof × List Int)
  | n::xs => if n>0 then readItems n.toNat xs else none
  | [] => none

def readPairs : Nat → List Int → Option (List Slab)
  | 0,[] => some []
  | 0,_ => none
  | _+1,[] => none
  | m+1,j::xs => do
    let (a,l) ← readProof xs
    let (b,t) ← readProof l
    return (j.toNat,a,b)::(← readPairs m t)

def witness (s : String) : Option Witness := do
  let n::xs ← (s.trimAscii.toString.splitOn " ").mapM String.toInt? | none
  if n<0 then return .interval (← readPairs n.natAbs xs)
  return .direct (← decode n.toNat xs)

def readAngles (L : List (List Arc)) (xs : List Int) : Option Table := do
  let mut table := []
  let mut tail0 := xs
  for w in L do
    let l := w.length
    let g := tail0.take l
    let ds := (tail0.drop l).take l
    if ds.length != l then failure
    let row : Row := w.zipWith (fun e z => ⟨e.1,e.2,z.1,z.2⟩) (g.zip ds)
    table := row::table
    tail0 := tail0.drop (2*l)
  if !tail0.isEmpty then failure
  return table

def main (args : List String) : IO Unit := do
  let [src,tbl,path,save] := args | throw (IO.userError "Usage  disks strings proofs retained")
  let f ← IO.FS.Handle.mk path .read
  let angles ← IO.FS.Handle.mk tbl .read
  let out ← IO.FS.Handle.mk save .write
  let mut serial := 0
  for line in ← IO.FS.lines src do
    let k::r::ws := line.splitOn " " | throw (IO.userError "short disk")
    let K := k.toNat!
    let R := r.toNat!
    let arcs := ws.map fun w => edges (w.toList.map fun a => a.toNat-48)
    let len := (← f.getLine).trimAscii.toString.toNat!
    unless (← angles.getLine).trimAscii.toString.toNat? == some len do
      throw (IO.userError s!"Count mismatch {serial}")
    let mut linear := 0
    let mut single := 0
    let mut joint := 0
    let mut mixed := 0
    for j in [:len] do
      let code := (← angles.getLine).trimAscii.toString
      let some X := readAngles arcs (code.toList.map fun a => (a.toNat:Int)-48) |
        throw (IO.userError "Bad table encoding")
      unless String.join (X.reverse.map encodeRow) == code do
        throw (IO.userError s!"Round trip {serial}/{j}")
      let some p := witness (← f.getLine) | throw (IO.userError s!"Unreadable certificate {serial}/{j}")
      match p with
      | .direct [] => out.putStrLn s!"{serial} {j} {code}"
      | .direct proof =>
        unless verify (if K=9 then 504 else 0) R K X proof do
          throw (IO.userError s!"Invalid linear certificate {serial}/{j}")
        linear := linear+1
        if mixedUsed proof then mixed := mixed+1
      | .interval l =>
        unless K=9 && accepted R X p do throw (IO.userError s!"Invalid interval certificate {serial}/{j}")
        if l.length=1 then single := single+1 else joint := joint+1
    IO.println s!"{serial} {K} {R} {len} {linear} {single} {joint} {len-linear-single-joint} {linear-mixed}"
    serial := serial+1
  unless (← f.getLine).isEmpty && (← angles.getLine).isEmpty do throw (IO.userError "Surplus rows")
