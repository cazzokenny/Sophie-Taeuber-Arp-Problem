import Excess
import RimReduction

open Polygon72 Net45 Flux82 Batch79 Rename79
namespace Screening85
set_option maxHeartbeats 1500000

def useDisk (r k : Nat) (A : MapWords) : Bool :=
  decide ((k=7 → 5≤r) ∧ 4≤A.length ∧
    (A.length=4 → k<9 ∧ r=k) ∧
    (r:Int)+excess A≤2*(A.length:Int) ∧
    tot A (fun w => (w.length:Int))=2*((A.length:Int)+k-1)-r)

def reduced (r k : Nat) := (candidates r k).filter (useDisk r k)

def Covers (k : Nat) (D : List Disk) :=
  ∀r,4≤r → r≤k → CoveredList r k D (reduced r k)

def plan (k : Nat) (D : List Disk) (f : Nat → List Link) :=
  (List.range (k+1)).all fun r =>
    decide (r<4) || checkList r k D (reduced r k) (f r)

theorem complete {k : Nat} {D : List Disk} {f : Nat → List Link} (p : plan k D f=true) :
    Covers k D := by
  intro r l b
  have y := List.all_eq_true.mp p r (List.mem_range.mpr (by omega))
  exact checkSound ((Bool.or_eq_true _ _ |>.mp y).resolve_left
    (fun t => (show ¬r<4 by omega) (of_decide_eq_true t)))

#print axioms complete
end Screening85
