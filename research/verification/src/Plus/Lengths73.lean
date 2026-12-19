import Plus.Parity73
open Poly Poly.Lengths Peel
namespace Exact.Data
set_option maxHeartbeats 1600000
variable {N m r : Nat} (d : Data N m r)
theorem ratio {i : Nat} (a : 1≤i) (b : i≤m) :
    i*d.u (i+1)≤((i:Rat)+1)*d.u i ∧ d.u i≤d.u (i+1) := by
  refine descend (P:=fun i => i*d.u (i+1)≤((i:Rat)+1)*d.u i ∧ d.u i≤d.u (i+1))
    (by dsimp only;rw [d.uStart,d.uTop];grind) ?_ a b
  intro j l h e
  have w := d.uLaw.straight d.M l (by omega)
  have p := Rat.mul_le_mul_of_nonneg_left e.2 (show (0:Rat)≤j from Rat.natCast_nonneg)
  have u := e.1;rw [cast1] at u
  have y : d.u (j+2)≤d.u (j+1)+d.u (j+1) := by
    have k := Rat.mul_le_mul_of_nonneg_right (show (0:Rat)≤j from Rat.natCast_nonneg)
      (Rat.le_of_lt (d.up (j:=j+1) (by omega) (by omega)))
    apply leScale (show 0<(j:Rat)+1 by have := Rat.natCast_pos.mpr l;grind)
    grind
  have e1 := Rat.mul_le_mul_of_nonneg_right u (show 0≤(j:Rat) from Rat.natCast_nonneg)
  have t := congrArg (fun s : Rat => s*((j:Rat)+1)) w
  have p1 := d.up (j:=j+1) (by omega) (by omega)
  dsimp only at t
  refine ⟨by grind,?_⟩
  apply leScale (Rat.mul_pos (show 0<(j:Rat)+1 by have := Rat.natCast_pos.mpr l;grind)
    (show 0<(j:Rat)+1 by have := Rat.natCast_pos.mpr l;grind))
  grind

theorem uBound {i : Nat} (a : 2≤i) (b : i≤m+1) :
    4*d.D≤3*d.u i^2 ∧ (3≤i → 9*d.D≤4*d.u i^2) := by
  by_cases z : i=m+1
  · rw [z,d.uTop]
    have p : (3:Rat)≤m := Rat.natCast_le_natCast.mpr d.nmin
    have := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt d.M)
    have := d.mD;have := d.M;grind
  have k := d.ratio (i:=i) (by omega) (by omega)
  have p := d.uLaw.product i (by omega) (by omega)
  have u := d.up (j:=i) (by omega) b
  have t := Rat.mul_le_mul_of_nonneg_right k.1 (Rat.le_of_lt u)
  have j := congrArg (fun x : Rat => x*i) p;dsimp only at j
  have h : (i:Rat)^2*d.D≤((i:Rat)+1)*d.u i^2 := by grind
  have ii : (2:Rat)≤i := Rat.natCast_le_natCast.mpr a
  have w := Rat.mul_nonneg (show 0≤(i:Rat)-2 by grind) (show 0≤3*(i:Rat)+2 by grind)
  have w' := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt d.M)
  constructor
  · apply leScale (by grind : 0<(i:Rat)+1);grind
  intro hh
  have ij : (3:Rat)≤i := Rat.natCast_le_natCast.mpr hh
  have v := Rat.mul_nonneg (show 0≤(i:Rat)-3 by grind) (show 0≤4*(i:Rat)+3 by grind)
  have v' := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt d.M)
  apply leScale (by grind : 0<(i:Rat)+1);grind

theorem vLong {i : Nat} (a : 2≤i) (b : i≤m+1) :
    d.A<d.v i^2 ∧ (3≤i → d.A*d.S^2<d.v i^2) := by
  have u := d.uBound a b
  have p := d.pa;have w := d.wp;have c := d.pc;have z := d.bounds
  have s : 4*d.S^2<9*d.W := by
    have := Rat.mul_le_mul_of_nonneg_right z.1 (Rat.le_of_lt c)
    unfold W S;grind
  have l : 3<4*d.W := by unfold W;grind
  have x : d.W*d.W*d.D=d.W*d.A := by rw [Rat.mul_assoc,d.WD]
  have v := Rat.mul_pos w w
  unfold Data.v
  constructor
  · have t := Rat.mul_le_mul_of_nonneg_left u.1 (Rat.le_of_lt v)
    have y := Rat.mul_lt_mul_of_pos_right l p
    grind
  · intro hh
    have t := Rat.mul_le_mul_of_nonneg_left (u.2 hh) (Rat.le_of_lt v)
    have y := Rat.mul_lt_mul_of_pos_right s p
    grind

theorem squareGrow {x y : Rat} (a : 0<x) (b : x≤y) : x^2≤y^2 := by
  have := Rat.mul_nonneg (show 0≤y-x by grind) (show 0≤y+x by grind);grind
theorem long (odd : N%2=1) {i : Nat} (a : 2≤i) (b : i≤m+1)
    {x} (h : d.atWeight i x) : 0<x ∧ d.A<x^2 := by
  have vp := d.vp (j:=i) (by omega) b
  have p := d.vLong a b
  have choice : d.v i≤x ∨ (3≤i ∧ d.v i≤x*d.S ∧ 0<x) := by
    rcases h with rfl|rfl|⟨w,rfl⟩
    · exact .inl (Rat.le_of_lt (d.vu (by omega) b))
    · exact .inl Rat.le_refl
    have k := (d.compare odd i a w).1
    have gp := d.gLaw.pos i (by omega) w
    unfold refSide rate at k
    split at k
    next j =>
      have q : d.W<d.Q := by
        rcases d.rem with t|t
        · have := d.oneBand t;have := d.ws;grind
        exact (d.twoBand t).1
      have := Rat.mul_lt_mul_of_pos_right q (d.up (j:=i) (by omega) b)
      left;unfold v;grind
    next j =>
      rcases d.rem with t|t
      · have e : d.Q=d.S := by unfold Q;rw [if_pos t]
        have z := Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt d.qp)
        have g : d.W/d.Q*d.u i*d.Q=d.v i := by
          rw [Rat.mul_assoc,Rat.mul_comm (d.u i),←Rat.mul_assoc,
            Rat.div_mul_cancel (by have := d.qp;grind)];rfl
        right;exact ⟨by omega,by rw [←e];grind,gp⟩
      · have := Rat.mul_lt_mul_of_pos_right (d.twoBand t).2.2.1 (d.up (j:=i) (by omega) b)
        left;unfold v;grind
  rcases choice with t|⟨l,e,j⟩
  · have := squareGrow vp t;grind
  · have q := squareGrow vp e
    have := p.2 l
    have s : 0<d.S := by have := d.pc;unfold S;grind
    exact ⟨j,small (Rat.mul_pos s s) (by grind)⟩
#print axioms long
end Exact.Data
