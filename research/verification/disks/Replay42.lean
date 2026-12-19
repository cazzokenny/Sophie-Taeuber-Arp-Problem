import EndChecks
open Poly HalfNet Search74 System75 Rebuild77
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace Readback

def mainRun : IO Unit := do
  let mut live := 0
  let mut total := 0
  let mut earlier := 0
  let mut negative := 0
  let mut members := 0
  for (word,c) in ContactOrder.joined do
    let X := word.map entries
    let A := X.flatten
    let r := (A.filter (fun e => !(A.any (reversePair e)))).length
    let P := X.map fun u => (u,point (cl c) u)
    unless allMatch P c r do
      throw (IO.userError s!"Record mismatch {total} at side {c.side}, rim {r}")
    let ok := trial c.side r 9 P
    unless ok==survivor c do throw (IO.userError s!"Classification mismatch {total}")
    let some (u,v) := P.head? | throw (IO.userError "No junction")
    let bad := (u, (⟨c.side,v.y⟩ : V))::P.drop 1
    if !(test c.side r bad) then negative := negative+1
    if ok then live := live+1
    if c.side<504 then earlier := earlier+1
    total := total+1
    -- Check all local menus, independent of the incidence reconstruction.
    for row in X do
      let w := row.map Pick.a
      unless (menu w).contains row do throw (IO.userError "Menu mismatch")
      members := members+1
  unless total=42 && live=12 && earlier=16 && negative=42 do
    throw (IO.userError "Unexpected totals")
  IO.println s!"Rebuilt {total} terminal records and all {total*9} raw and tight boxes."
  IO.println s!"Verified {members} junction rows against their respective direction menus."
  IO.println s!"Per-piece tests kept {live} records, rejected {total-live}, with {earlier} records below side 504."
  IO.println s!"Rejected {negative} perturbed coordinate lists."

end Readback

#eval Readback.mainRun
