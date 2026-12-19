import Plus.TwinMoment
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {s : Int} {ps : List Box} {q C D : Box} {i : Axis}

def number : Axis → Nat | .x => 0 | .y => 1 | .z => 2
def upper (q : Box) := q.f-q.b-q.c
def lower (q : Box) := q.d-(q.e-q.a)
def row (r : Rat) (q : Box) : Row :=
  ⟨q.a*r,q.b*r,((upper q:Rat)+lower q)*(1/2)*r,((upper q:Rat)-lower q)*(1/2)*r⟩
def tile (s : Int) (q : Box) : Figure := fun i => row (s:Rat)⁻¹ (axes (number i) q)
def delta (s : Int) (q : Box) : Rat := (lengthDiff q:Rat)*(s:Rat)⁻¹

theorem rowHeight (r : Rat) (q : Box) : (row r q).h=((q.b-q.a:Int):Rat)*r := by
  simp only [Row.h,row,Rat.intCast_sub];grind

theorem rowLengths (h : q.ok) (r : Rat) (u : 0<r) :
    0<(row r q).h ∧ (-(row r q).u≤(row r q).v ∧ (row r q).v≤(row r q).u) ∧
    (-(row r q).h≤2*(row r q).v ∧ 2*(row r q).v≤(row r q).h) := by
  unfold Box.ok at h
  have m : 0≤r := by grind
  have a := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (show 0≤upper q by unfold upper;omega)) m
  have b := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (show 0≤lower q by unfold lower;omega)) m
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
    (show -(q.b-q.a)≤upper q-lower q by unfold upper lower;omega)) m
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
    (show upper q-lower q≤q.b-q.a by unfold upper lower;omega)) m
  have e := Rat.mul_pos (Rat.intCast_pos.mpr (show 0<q.b-q.a by omega)) u
  simp only [Row.h,row,Rat.intCast_sub,Rat.intCast_neg] at c d e ⊢;grind

theorem spanTile (s : Int) (q : Box) (i : Axis) :
    (tile s q i).h=(tile s q (nxt i)).u+(tile s q (prev i)).u := by
  cases i <;> simp [tile,Row.h,row,upper,lower,number,axes,nxt,prev,mirror,swapZ,
    Rat.intCast_sub,Rat.intCast_neg] <;> grind

theorem difference (s : Int) (q : Box) (i : Axis) :
    2*(tile s q i).v=(if i=.z then -delta s q else delta s q) := by
  cases i <;> simp [tile,row,upper,lower,number,axes,mirror,swapZ,delta,lengthDiff,J,
    Rat.intCast_sub,Rat.intCast_neg] <;> grind

theorem tileArea (s : Int) (q : Box) (i : Axis) :
    (tile s q i).u*(tile s q i).h+
      (tile s q (nxt i)).u*(tile s q (prev i)).u-(tile s q i).v^2 =
      (q.area:Rat)*(1/2)*((s:Rat)⁻¹)^2 := by
  cases i <;> simp [tile,Row.h,row,upper,lower,number,axes,nxt,prev,mirror,swapZ,
    Box.area,Rat.intCast_sub,Rat.intCast_neg,Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_add,
    Rat.intCast_ofNat] <;> grind

theorem normalizedArea (g : EqualGrid s p ps) (f : q∈ps) :
    (p:Rat)*((q.area:Rat)*(1/2)*((s:Rat)⁻¹)^2)=3 := by
  have a := congrArg (fun t : Int => (t:Rat)) (g.areas q f)
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,Rat.intCast_natCast] at a
  have h := Rat.mul_inv_cancel (s:Rat) (by have := Rat.intCast_pos.mpr g.side;grind)
  calc
    _ = ((p:Rat)*q.area)*(1/2)*((s:Rat)⁻¹)^2 := by grind
    _ = 3*((s:Rat)*(s:Rat)⁻¹)^2 := by rw [a];grind
    _ = _ := by rw [h];grind

theorem fitTile (g : EqualGrid s p ps) (f : q∈ps) (i : Axis) :
    -1≤(tile s q i).lo ∧ (tile s q i).hi≤1 := by
  have c := Junction.coordinates (g.ok _ f) (q:=hex s) (fun _ => Trident.inFrame g f)
  simp only [hex] at c
  have b : -s≤(axes (number i) q).a ∧ (axes (number i) q).b≤s := by
    cases i <;> simp [number,axes,mirror,swapZ] <;> omega
  have u := Rat.intCast_pos.mpr g.side
  have v : 0≤(s:Rat)⁻¹ := by have := Rat.inv_pos.mpr u;grind
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr b.1) v
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr b.2) v
  have e := Rat.mul_inv_cancel (s:Rat) (by grind)
  rw [Rat.intCast_neg] at a
  simp only [tile,row];grind

theorem goodTile (g : EqualGrid s p ps) (f : q∈ps) : Good p (tile s q) := by
  have t (i) := rowLengths (preserve (number i) q (g.ok _ f)) _ (Rat.inv_pos.mpr (Rat.intCast_pos.mpr g.side))
  exact ⟨spanTile s q,fun i => (t i).1,fitTile g f,fun i => (t i).2.1,fun i => (t i).2.2,
    fun i => by rw [tileArea];exact normalizedArea g f⟩
end Two20
