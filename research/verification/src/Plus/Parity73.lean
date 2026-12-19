import Plus.Arith
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1500000
theorem Hot.reduce {k l : Nat} {x : Rat} (h : Hot (k+l) (x*2^l)) : Hot k x := by
  obtain ⟨a,b,w,r⟩ := h
  refine ⟨a,b,w,?_⟩
  have t : (0:Rat)<2^l := by
    clear r
    induction l with
    | zero => simp;grind
    | succ l ih => rw [Rat.pow_succ];exact Rat.mul_pos ih (by grind)
  apply canc t
  rw [powSum] at r;grind
namespace Data
variable {N m r : Nat} (d : Data N m r)
theorem full (j : Nat) :
    (j*d.A+d.delta)*↑(2*N*N:Nat)=↑(6*N*j+r*r:Nat) := by
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  calc
    _ = 6*N*j+(d.c*N)^2 := by
      rw [show ((j:Rat)*d.A+d.delta)*(2*N*N)=2*j*N*(d.A*N)+(2*d.delta)*N*N by grind,d.area,d.de]
      grind
    _ = _ := by rw [d.clip];grind

theorem gStart (odd : N%2=1) : Hot 1 (d.g d.ell) := by
  unfold g;rw [top]
  have a := d.firstE
  split at a
  next z =>
    rw [if_pos z]
    exact evenOver (N+1) N (by omega) odd a.eq
  next z =>
    rw [if_neg z]
    exact evenOver (N*N+N+2) (N*(N+2)) (by rw [Nat.add_mod (N*N+N),Nat.add_mod (N*N),Nat.mul_mod,odd])
      (by rw [Nat.mul_mod,odd,Nat.add_mod,odd]) a.eq

theorem gParity (odd : N%2=1) {j : Nat} (l : 1≤j) (h : j≤d.ell) :
    side j 1 (d.g j) := by
  have k : d.ell%2=0 := by unfold ell;have := d.cnt;have := d.rem;omega
  have one (v : Nat) (hr : r=1) : Cold 1 (v*d.A+d.delta) ∧ Hot 0 ((v*d.A+d.delta)*2) := by
    have e := d.full v
    have n : (6*N*v+r*r)%2=1 := by rw [Nat.add_mod,Nat.mul_mod (6*N),Nat.mul_mod 6,hr];simp
    have p := Rat.mul_nonneg (show (0:Rat)≤v by exact Rat.natCast_nonneg) (Rat.le_of_lt d.pa)
    have z := d.dp
    refine ⟨evenUnder _ _ n (by rw [Nat.mul_mod,Nat.mul_mod 2];simp) (by grind) e,?_⟩
    apply (fromOdd (oddFrac (6*N*v+r*r) (N*N) n (by rw [Nat.mul_mod,odd]) ?_)).1
    rw [←e];simp only [Rat.natCast_mul,Rat.natCast_ofNat];grind
  have two (v : Nat) (hr : r=2) : (v*d.A+d.delta)*↑(N*N:Nat)=↑(3*N*v+2:Nat) := by
    have e := d.full v
    have e2 : (r:Rat)=2 := congrArg (fun t : Nat => (t:Rat)) hr
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,e2] at e ⊢
    grind
  have result : side j (if r=1 ∧ j%2=1 then 2 else 1) (d.g j) := by
    refine descend (P:=fun i => side i (if r=1 ∧ i%2=1 then 2 else 1) (d.g i))
      (by simp only [side,k,if_pos,show ¬(r=1 ∧ 0=1) by omega];exact d.gStart odd) ?_ l h
    intro i lo hi ih
    have e := d.gLaw.product i lo hi
    have f : d.g (i+1)*d.g i=i*d.A+d.delta := by grind
    rcases d.rem with hr|hr
    · have a := one i hr
      by_cases z : i%2=0
      · have g : Cold 2 (d.g (i+1)) := by
          simpa [side,hr,show (i+1)%2=1 by omega] using ih
        have w := productC g a.2 (show d.g (i+1)*(d.g i*2)=(i*d.A+d.delta)*2 by rw [←Rat.mul_assoc,f])
        have b : Hot (1+1) (d.g i*2^1) := by simpa using w
        simpa [side,z] using Hot.reduce b
      · have g : Hot 1 (d.g (i+1)) := by
          simpa [side,show (i+1)%2=0 by omega] using ih
        simpa [side,hr,show i%2=1 by omega] using productH g a.1 f
    · have a := two i hr
      have w : (N*N)%2=1 := by rw [Nat.mul_mod,odd]
      by_cases z : i%2=0
      · have g : Cold 1 (d.g (i+1)) := by
          simpa [side,hr,show (i+1)%2=1 by omega] using ih
        have b := evenOver _ _ (by rw [Nat.add_mod,Nat.mul_mod (3*N),z];simp) w a
        simpa [side,hr,z] using (productC g b f).shrink (l:=1) (by omega)
      · have g : Hot 1 (d.g (i+1)) := by
          simpa [side,hr,show (i+1)%2=0 by omega] using ih
        have b := oddFrac _ _ (by rw [Nat.add_mod,Nat.mul_mod (3*N),Nat.mul_mod 3,odd,show i%2=1 by omega]) w a
        simpa [side,hr,z] using productH g (fromOdd b).2 f
  exact result.shrink (by split <;> omega)
#print axioms gParity
end Data
end Exact
