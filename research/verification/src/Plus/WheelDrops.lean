import Plus.WheelCurve
namespace Wheel12
open Peel
set_option maxHeartbeats 1100000
variable {w : Rat} {m i j : Nat}
theorem positiveLevel (p : 0<w) (l : i≤m) : 0<level w m i := by
  induction i with
  | zero => change (0:Rat)<1;decide
  | succ i ih =>
    have a := steps p m i
    have b := firstNeg p (show i<m by omega)
    have c := ih (by omega)
    apply Rat.lt_of_mul_lt_mul_left (c:=1-loc w m i) _ (by grind)
    have t := Rat.mul_pos (by grind : 0 < -loc w m i) c;grind

theorem falling (p : 0<w) (l : i<m) : level w m (i+1)<level w m i := by
  have a := steps p m i
  have b := firstNeg p l
  have c := positiveLevel p (show i+1≤m by omega)
  apply Rat.lt_of_mul_lt_mul_left (c:= -loc w m i) _ (by grind)
  grind

theorem lessLevel (p : 0<w) (l : i<j) (t : j≤m) : level w m j<level w m i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := falling p (show j<m by omega)
    by_cases e : i=j
    · rwa [e]
    have := ih (by omega) (by omega);grind

def slope (m i : Nat) := level 1 m i-level 1 m (i+1)

theorem slopePos (p : i<m) : 0<slope m i := by
  have a := falling (by decide : (0:Rat)<1) p
  unfold slope; grind

theorem steeper (p : i+1<m) : slope m i<slope m (i+1) := by
  have a := steps (by decide : (0:Rat)<1) m i
  have b := steps (by decide : (0:Rat)<1) m (i+1)
  have c := firstNeg (by decide : (0:Rat)<1) p
  have d := twice 1 m i;have e := twice 1 m (i+1)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at e
  have q : loc 1 m i = loc 1 m (i+1)-2 := by grind
  rw [q] at a
  have t := slopePos (show i<m by omega)
  apply Rat.lt_of_mul_lt_mul_left (c:=1-loc 1 m (i+1)) _ (by grind)
  unfold slope at *; grind

theorem moreSlope (l : i<j) (t : j<m) : slope m i<slope m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · rw [e];exact steeper t
    have := ih (by omega) (by omega);have := steeper t;grind

theorem oddLoc (m i : Nat) : Odd (2*loc 1 m i) ∧ Odd (2*loc 1 m i-2) := by
  have a := twice 1 m i
  have f : 2*loc 1 m i = (↑(3+4*(i:Int)-4*m:Int):Rat) := by
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast]
    grind
  have g : 2*loc 1 m i-2 = (↑(1+4*(i:Int)-4*m:Int):Rat) := by
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast]
    grind
  exact ⟨f.symm ▸ oddInt _ (by omega),g.symm ▸ oddInt _ (by omega)⟩

theorem oddLevel (m i : Nat) : Odd (level 1 m i) := by
  induction i with
  | zero => exact oddOne
  | succ i ih =>
    have a := steps (by decide : (0:Rat)<1) m i
    obtain ⟨u,v⟩ := oddLoc m i
    apply v.cancel
    rw [show (2*loc 1 m i-2)*level 1 m (i+1)=2*loc 1 m i*level 1 m i by grind]
    exact u.mul ih

theorem slopeEven (m i : Nat) : ¬Odd (slope m i) := by
  intro o
  have h := (oddLoc m i).1.mul o
  have a := steps (by decide : (0:Rat)<1) m i
  have e : 2*loc 1 m i*slope m i= (↑(-2:Int):Rat)*level 1 m (i+1) := by
    unfold slope; rw [Rat.intCast_neg,Rat.intCast_ofNat]; grind
  rw [e] at h;exact oddEven (oddLevel m (i+1)) (-2) rfl h

theorem levelInj (a : i≤m) (b : j≤m) (e : level 1 m i=level 1 m j) : i=j := by
  by_cases u : i<j
  · have := lessLevel (by decide : (0:Rat)<1) u b;grind
  by_cases v : j<i
  · have := lessLevel (by decide : (0:Rat)<1) v a;grind
  omega
theorem slopeInj (a : i<m) (b : j<m) (e : slope m i=slope m j) : i=j := by
  by_cases u : i<j
  · have := moreSlope u b;grind
  by_cases v : j<i
  · have := moreSlope v a;grind
  omega
end Wheel12
