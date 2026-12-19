import Residue7
open Pack104 Sparse97

/- Read proposals in lockstep with the original archive. The driver does
not provide kernel evidence for a closed evaluation of a plan. -/
def integers (f : IO.FS.Handle) : IO (List Int) := do
  let l ← f.getLine
  let some z := (l.trimAscii.toString.splitOn " ").mapM String.toInt?
    | throw (IO.userError "invalid integer")
  return z

def proposal (f : IO.FS.Handle) (i : Nat) : IO Plan := do
  let [key,b,m,s,d,x,y,z] ← integers f | throw (IO.userError "plan header")
  unless key=i do throw (IO.userError s!"wrong key at {i}")
  let mut seeds := #[]
  for _ in [:x.toNat] do
    let j::F ← integers f | throw (IO.userError "seed")
    seeds := seeds.push (j.toNat,F.map Int.toNat)
  let mut rules : Array Rule := #[]
  for _ in [:y.toNat] do
    let a::w::g::h::u::F ← integers f | throw (IO.userError "rule")
    rules := rules.push ⟨(a.toNat,w.toNat),g,(h.toNat,u.toNat),F.map Int.toNat⟩
  let mut stages : Array Move := #[]
  for _ in [:z.toNat] do
    let [a,w,t,r,g,h,u] ← integers f | throw (IO.userError "stage")
    stages := stages.push ⟨(a.toNat,w.toNat),t,r,g,(h.toNat,u.toNat)⟩
  return ⟨⟨b.toNat,m.toNat,s.toNat,d.toNat⟩,seeds.toList,rules.toList,stages.toList⟩

def main (args : List String) : IO Unit := do
  let [bank,plans] := args | throw (IO.userError "expected system file and proposed plans")
  let f ← IO.FS.Handle.mk bank .read
  let p ← IO.FS.Handle.mk plans .read
  let mut pos := 0
  let mut count := 0
  for i in Residue7.keys do
    while pos < i do
      let _ ← f.getLine
      pos := pos+1
    let l ← f.getLine
    pos := pos+1
    let _::"mat"::w := l.trimAscii.toString.splitOn " " | throw (IO.userError s!"header {i}")
    let some e := (w.mapM String.toInt?).bind parseEntry | throw (IO.userError s!"record {i}")
    let q ← proposal p i
    unless Pack104.check e q do throw (IO.userError s!"failed plan {i}")
    count := count+1
    IO.println s!"PASS {i} rows {q.rules.length} stages {q.stages.length}"
  unless count=160 && (← p.getLine).isEmpty do throw (IO.userError "incomplete proposal check")
  IO.println "PASS 160 proposed plans in the Lean interpreter. Kernel proofs remain open."
