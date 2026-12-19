import Plus.StepSieve
namespace Gaps05
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def orient (c : Code) : Code :=
  if c.1<0 then (-c.1,-c.2.1,-c.2.2) else c

def row (r : Nat) (i j : Int) : List Code :=
  (((codes r i j).filter (allowed r i j)).map orient).eraseDups

def size (r : Nat) (i j : Int) : Nat := 4*(row r i j).length

/-- Four times the number of normalized codes. This numerical identity
does not itself identify the codes with a Selmer group. -/
theorem allCells :
    (residues.map fun r => casesIJ.map fun ij => size r ij.1 ij.2) =
      [[32,16,16,16],[8,8,16,4],[4,8,8,8],[4,4,8,8],[8,8,4,4],
       [8,4,4,4],[4,4,8,8],[16,8,8,8]] := by decide +kernel

theorem fourCells :
    (residues.all fun r => casesIJ.all fun ij =>
      (size r ij.1 ij.2 == 4) == small r ij.1 ij.2) = true := by decide +kernel
end Gaps05
