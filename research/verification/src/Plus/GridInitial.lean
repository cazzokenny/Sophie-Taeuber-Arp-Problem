import Plus.GridTangent
import Plus.WidthCentre
open Mixed Drift
namespace Screen
set_option maxHeartbeats 1200000

def ones : Six Rat := ⟨1,1,1,1,1,1⟩

theorem rectangle (p : Six Rat) (i : Dir) :
    2*width i p*width (nxt i) p-area p =
    (Drift.get (C p) (nxt (nxt i)))^2 + (Drift.get (C p) (opp (nxt (nxt i))))^2 := by
  cases i <;> simp only [area,form,C,dot,width,Drift.get,nxt,opp] <;> grind

theorem spanNonneg {p : Six Rat} (l : sides (C p)) (i : Dir) : 0≤width i p := by
  unfold sides at l
  cases i <;> simp only [width,nxt,opp,Drift.get,C] at * <;> grind

theorem span {p b : Six Rat} {w : Rat} (l : sides (C p)) (h : below p b)
    (outer : below b ones) (e : 3*area p=2*w) (i : Dir) : w≤6*width i b := by
  have u := rectangle p i
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=Drift.get (C p) (nxt (nxt i)))
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=Drift.get (C p) (opp (nxt (nxt i))))
  have q : width i p≤width i b ∧ width (nxt i) p≤2 := by
    simp only [below,ones] at h outer
    cases i <;> simp only [width,nxt,opp,Drift.get] <;> grind
  have := Rat.mul_le_mul_of_nonneg_left q.2 (spanNonneg l i)
  grind

theorem sumBound {p b : Six Rat} {w : Rat} (l : sides (C p)) (h : below p b)
    (e : 3*area p=2*w) (weights : w=1 ∨ w=5) :
    (w=1 → 2≤sum b) ∧ (w=5 → 4≤sum b) := by
  have v : sides (C ones) := by unfold sides;decide +kernel
  have a : 0<area ones := by decide +kernel
  have k : area ones=6 := by decide +kernel
  have j : 0<area p := by grind
  have x : dot (C ones) b=sum b := by simp only [dot,C,ones,sum];grind
  constructor
  · intro g
    have := row504 (T:=2) (U:=1) v l h a j (by decide +kernel) e (by rw [g,k];decide +kernel)
    rw [x] at this;grind
  intro g
  have := row504 (T:=4) (U:=1) v l h a j (by decide +kernel) e (by rw [g,k];decide +kernel)
  rw [x] at this;grind
#print axioms span
#print axioms sumBound
end Screen
