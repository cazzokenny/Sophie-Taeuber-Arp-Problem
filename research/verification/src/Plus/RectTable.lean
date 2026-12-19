import Plus.RectUnique
namespace Rect.Census
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
def levels : List Nat := [138, 136, 136, 136, 134, 132, 132, 130, 128, 128, 128, 128, 128, 128, 128, 126, 124, 124, 122, 120, 120, 120, 118, 116, 116, 114, 112, 112, 112, 112, 110, 108, 108, 106, 104, 104, 104, 102, 100, 100, 98, 96, 96, 96, 96, 96, 94, 92, 92, 90, 88, 88, 88, 86, 84, 84, 82, 80, 80, 80, 80, 78, 76, 76, 74, 72, 72, 72, 70, 68, 68, 66, 64, 64, 64, 64, 64, 64, 62, 60, 60, 58, 56, 56, 56, 54, 52, 52, 50, 48, 48, 48, 48, 46, 44, 44, 42, 40, 40, 40, 38, 36, 36, 34, 32, 32, 32, 32, 32, 30, 28, 28, 26, 24, 24, 24, 22, 20, 20, 18, 16, 16, 16, 16, 14, 12, 12, 10, 8, 8, 8, 6, 4, 4]
def ascending (i : Nat) := 3+i
def descending (i : Nat) := 139-i
def mark (t : Nat) := levels[t-1]?.getD 0
def good (i : Nat) : Bool := decide (
    4≤mark (i+1) ∧ mark (i+1)≤138 ∧
    possible ascending 136 134 (i+1) (mark (i+1)-3) ∧
    possible descending 136 134 (134-i) (139-mark (i+1)))
theorem table : levels.length=134 ∧
    ¬(2:Nat)^135∣chain ascending 0 136 ∧ ¬(2:Nat)^135∣chain descending 0 136 ∧
    (List.range 134).all good=true := by decide +kernel
#print axioms table
end Rect.Census
