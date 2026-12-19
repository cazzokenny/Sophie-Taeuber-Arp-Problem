import Plus.Window
open Poly Poly.Lengths Peel
namespace Exact.Data
set_option maxHeartbeats 1800000
variable {N m r : Nat} (d : Data N m r)
theorem midrange (odd : N%2=1) {j : Nat} (l : 2≤j) (h : j≤d.ell) :
    ((m:Rat)-1)*d.u j<m*d.g j ∧ (m:Rat)*d.g j<(m+1)*d.v j ∧
    (d.u j<d.g j ∨ d.g j<d.v j ∨ (d.v j<d.g j ∧ d.g j<d.u j)) := by
  have z := d.compare odd j l h;unfold refSide at z
  have q := d.window j
  have u := d.up (j:=j) (by omega) (d.cap h)
  have w := d.weight
  have e : (m:Rat)-1<m*d.rate j := by
    apply small d.pa
    rw [show (m*d.rate j)*d.A=(m*d.A)*d.rate j by grind,←w]
    rw [show ((m:Rat)-1)*d.A=m*d.A-d.A by grind,←w];grind
  have f : (m:Rat)*(d.rate j*d.F)<(m+1)*d.W := by
    have t := Rat.mul_lt_mul_of_pos_left q.2.1 d.mp;grind
  have p := Rat.mul_lt_mul_of_pos_right e u
  have v := Rat.mul_lt_mul_of_pos_right f u
  have t := Rat.mul_le_mul_of_nonneg_left z.1 (Rat.le_of_lt d.mp)
  have t' := Rat.mul_le_mul_of_nonneg_left z.2 (Rat.le_of_lt d.mp)
  unfold Data.v
  refine ⟨by grind,by grind,?_⟩
  rcases q.2.2 with a|a|⟨a,b⟩
  · have := Rat.mul_lt_mul_of_pos_right a u;grind
  · have := Rat.mul_lt_mul_of_pos_right a u;grind
  · have := Rat.mul_lt_mul_of_pos_right a u
    have := Rat.mul_lt_mul_of_pos_right b u;grind

def atWeight (j : Nat) (x : Rat) :=
  x=d.u j ∨ x=d.v j ∨ (j≤d.ell ∧ x=d.g j)
theorem slot {j : Nat} (b : Bool) : d.atWeight j (d.X b j) := by
  unfold atWeight X;split <;> grind
theorem ranges (odd : N%2=1) {j : Nat} (l : 2≤j) (h : j≤m+1) {x} (hx : d.atWeight j x) :
    ((m:Rat)-1)*d.u j<m*x ∧ (m:Rat)*x<(m+1)*d.v j := by
  have up := d.up (j:=j) (by omega) h
  have wp := d.vp (j:=j) (by omega) h
  have lo : (m:Rat)-1<m*d.W := by
    apply small d.pa
    rw [show (m*d.W)*d.A=(m*d.A)*d.W by grind,←d.weight,show ((m:Rat)-1)*d.A=m*d.A-d.A by grind,←d.weight]
    have := d.unitGap;grind
  have hi : (m:Rat)<(m+1)*d.W := by
    have := Rat.mul_lt_mul_of_pos_left d.unitGap.1 d.mp
    have := d.weight;grind
  have e := Rat.mul_lt_mul_of_pos_right lo up
  have f := Rat.mul_lt_mul_of_pos_right hi up
  rcases hx with rfl|rfl|⟨q,rfl⟩
  · unfold v;grind
  · unfold v at *;grind
  · have := d.midrange odd l q;grind

theorem advance {i j : Nat} (l : 1≤i) (h : j≤m+1) (lt : i<j) (par : i%2=j%2) :
    ((m:Rat)+1)*d.v i ≤ m*d.v j ∧ (m:Rat)*d.u i ≤ (m-1)*d.u j := by
  have k : i+2≤m+1 := by omega
  have w : (i:Rat)+1≤m := by rw [←cast1];exact Rat.natCast_le_natCast.mpr (by omega)
  have z := d.uLaw.straight d.M l k
  have a : d.u (i+2)≤d.u j := by
    by_cases t : i+2=j
    · rw [t];exact Rat.le_refl
    exact Rat.le_of_lt (d.uLaw.less d.M (by omega) h (by omega) (by omega))
  have e := d.uLaw.less d.M l k (by omega) (by omega)
  have t := Rat.mul_le_mul_of_nonneg_right w (show 0≤d.u (i+2)-d.u i by grind)
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt d.mp)
  have c := Rat.mul_le_mul_of_nonneg_left a (show 0≤(m:Rat)-1 by have := d.mp;have := Rat.natCast_le_natCast.mpr d.nmin;grind)
  have p : ((m:Rat)+1)*d.u i≤m*d.u j := by grind
  have r := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt d.wp)
  unfold v;exact ⟨by grind,by grind⟩

theorem ordered (odd : N%2=1) {i j : Nat} (l : 2≤i) (h : j≤m+1)
    (ij : i<j) (par : i%2=j%2) {x y} (a : d.atWeight i x) (b : d.atWeight j y) :
    x<y := by
  have p := d.advance (i:=i) (by omega) h ij par
  have w := d.ranges odd l (by omega) a
  have v := d.ranges odd (by omega) h b
  have ui := d.vu (j:=i) (by omega) (by omega)
  have uj := d.vu (j:=j) (by omega) h
  have u : x<d.v j := small d.mp (by grind)
  have z : d.u i<y := small d.mp (by grind)
  rcases a with rfl|rfl|⟨_,rfl⟩ <;> rcases b with rfl|rfl|⟨t,rfl⟩ <;> try grind
  exact d.gLaw.less d.pa (by omega) t ij par
#print axioms ordered
end Exact.Data
