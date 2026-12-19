import Plus.StepLawImage
open Gaps05
namespace Curve05
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000
variable {p : Nat} {i j : Int}

theorem unitCells :
    (residues.all fun r => casesIJ.all fun t =>
       (row r t.1 t.2).contains (1,1,1))=true := by decide +kernel

theorem origin (h : Parameters p i j) : (1,1,1)∈row (p%24) i j := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp unitCells _ (residue h.prime h.large))
    _ h.pair
  exact List.contains_iff_mem.mp t
end Curve05
