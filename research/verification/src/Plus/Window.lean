import Plus.Bands
open Poly Poly.Lengths Peel
namespace Exact.Data
set_option maxHeartbeats 1600000
variable {N m r : Nat} (d : Data N m r)
theorem fp0 : 0<d.F := by have := d.fp;grind
theorem fmul : 4*d.A*(d.F-1)=d.c^2 := by
  have z : (d.F-1)*(2*d.A)=d.delta := by
    unfold F
    rw [show 1+d.delta/(2*d.A)-1=d.delta/(2*d.A) by grind,
      Rat.div_mul_cancel (by have := d.pa;grind)]
  have := d.de;grind
theorem ac : 3*d.c=r*d.A := by
  apply canc d.pn
  rw [Rat.mul_assoc,Rat.mul_assoc (r:Rat),d.clip,d.area];grind
theorem unitGap : 1<d.W+d.A ∧ d.W-d.A<d.W*d.W := by
  have := d.bounds;have := d.pc;have := Rat.mul_pos d.pc d.pc
  unfold W;grind

theorem oneBand (h : r=1) :
    1<d.Q ∧ d.Q*d.F<d.W+d.A ∧ (d.W/d.Q)*d.F<d.W ∧ d.W-d.A<d.W*(d.W/d.Q) := by
  have ac := d.ac
  have r1 := congrArg (fun t : Nat => (t:Rat)) h
  dsimp only at r1;rw [r1] at ac
  have a : d.A=3*d.c := by grind
  have t := d.fmul
  rw [a] at t
  have f : 12*(d.F-1)=d.c := canc d.pc (by grind)
  have q : d.Q=1+d.c := by unfold Q;rw [if_pos h];rfl
  have := d.bounds;have := d.pc
  have b := Rat.mul_lt_mul_of_pos_right (show d.c<1 by grind) d.pc
  have z := Rat.mul_pos d.pc d.pc
  have eq : 12*d.F=12+d.c := by grind
  have y := congrArg (fun t : Rat => t*d.c) eq;dsimp only at y
  have u : d.F<d.Q := by grind
  have w := Rat.div_mul_cancel (a:=d.W) (b:=d.Q) (by have := d.qp;grind)
  have pos : 0<d.W/d.Q := by rw [Rat.div_def];exact Rat.mul_pos d.wp (Rat.inv_pos.mpr d.qp)
  have s := Rat.mul_lt_mul_of_pos_left u pos
  refine ⟨by grind,?_,by grind,?_⟩
  · rw [q];unfold W;grind
  · apply small d.qp
    rw [Rat.mul_assoc d.W,w,q,a];unfold W;grind

theorem twoBand (h : r=2) :
    d.W<d.Q ∧ d.Q*d.F<1 ∧ d.W<d.W/d.Q ∧ d.W/d.Q*d.F<1 := by
  have ac := d.ac
  have r2 := congrArg (fun t : Nat => (t:Rat)) h
  dsimp only at r2;rw [r2] at ac
  have a : 2*d.A=3*d.c := by grind
  have t := d.fmul
  have e := congrArg (fun x : Rat => x*(d.F-1)) a;dsimp only at e
  have f : 6*d.F=6+d.c := canc d.pc (by grind)
  have q : d.Q=1+d.c-d.t := by unfold Q;rw [if_neg (by omega)];rfl
  have := d.bounds;have := d.pc;have := d.tip
  have b := Rat.mul_lt_mul_of_pos_right (show d.c<1 by grind) d.pc
  have z := Rat.mul_pos d.pc d.pc
  have c1 := Rat.mul_lt_mul_of_pos_right (show 3*d.c<1 by grind) d.pc
  have c2 := Rat.mul_lt_mul_of_pos_right c1 d.pc
  have q1 : 2*d.Q*(1+d.c)=2+d.c+d.c^2 := by rw [q];grind
  have a1 := congrArg (fun x : Rat => x*d.c) q1
  have a2 := congrArg (fun x : Rat => x*(1+d.c)*d.Q) f
  have a3 := congrArg (fun x : Rat => x*(1+d.c)*d.W) f
  dsimp only at a1 a2 a3
  have u : d.Q*d.F<1 := by apply small (show 0<1+d.c by grind);grind
  have v : d.W*d.F<d.Q := by
    apply small (show 0<1+d.c by grind)
    have := Rat.mul_pos z d.pc
    unfold W at a3 ⊢;grind
  have y := Rat.mul_lt_mul_of_pos_left d.fp d.wp
  have y1 := Rat.mul_lt_mul_of_pos_left d.fp d.qp
  have y2 := Rat.mul_lt_mul_of_pos_left (show d.Q<1 by grind) d.wp
  have w := Rat.div_mul_cancel (a:=d.W) (b:=d.Q) (by have := d.qp;grind)
  refine ⟨by grind,u,small d.qp (by grind),small d.qp ?_⟩
  rw [Rat.mul_assoc,Rat.mul_comm d.F,←Rat.mul_assoc,w];grind

theorem window (j : Nat) :
    d.W-d.A<d.W*d.rate j ∧ d.rate j*d.F<d.W+d.A ∧
    (1<d.rate j ∨ d.rate j*d.F<d.W ∨ (d.W<d.rate j ∧ d.rate j*d.F<1)) := by
  have g := d.unitGap;have p := d.pa;have w := d.wp
  rcases d.rem with h|h
  · have z := d.oneBand h
    have t := Rat.mul_lt_mul_of_pos_left z.1 d.wp
    unfold rate;split <;> grind
  · have z := d.twoBand h
    have t := Rat.mul_lt_mul_of_pos_left z.1 d.wp
    have t' := Rat.mul_lt_mul_of_pos_left z.2.2.1 d.wp
    unfold rate;split <;> grind
#print axioms window
end Exact.Data
