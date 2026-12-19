import PrimeProducts
import HornerRows
namespace Sparse97
open Prime98
set_option maxHeartbeats 1200000

structure Certificate where
  instructions : List Command
  H : Pol
  factors : List Factor
  positive : Bool
  deriving Repr

def certify (P : Rows) (c : Certificate) : Bool :=
  c.factors.all (safe c.positive) &&
  let B := chain P c.instructions
  (horner B c.H (polynomial c.factors)).1.isEmpty

theorem exclude {x : Point} {P : Rows} {c : Certificate} (e : certify P c=true)
    (pos : c.positive=true → 0<val x c.H) : ¬zeroAt x P := by
  intro h
  simp only [certify,Bool.and_eq_true,List.isEmpty_iff] at e
  exact noZero pos e.1 (vanished (chainZero h _) e.2)

def factorsOnly (P : Rows) (c : Certificate) :=
  !c.positive && certify P c

theorem reject {P : Rows} {c : Certificate}
    (e : factorsOnly P c=true) (x : Point) : ¬zeroAt x P := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
  exact exclude b (by intro q;rw [q] at a;contradiction)

#print axioms exclude
#print axioms reject
end Sparse97
