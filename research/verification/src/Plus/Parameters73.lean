import Plus.Walk
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1500000
structure Data (N m r : Nat) where
  cnt : N=3*m+r
  rem : r=1 ∨ r=2
  big : 11≤N
  A : Rat
  c : Rat
  t : Rat
  area : A*N=3
  clip : c*N=r
  tip : 2*(1+c)*t=2*A+c^2

namespace Data
variable {N m r : Nat}
def init (cnt : N=3*m+r) (rem : r=1 ∨ r=2) (big : 11≤N) : Data N m r := by
  let A := 3/(N:Rat)
  let c := (r:Rat)/N
  have pn := Rat.natCast_pos.mpr (show 0<N by omega)
  have pc : 0<c := by
    unfold c;rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.inv_pos.mpr pn)
  exact ⟨cnt,rem,big,A,c,(2*A+c^2)/(2*(1+c)),Rat.div_mul_cancel (by grind),
    Rat.div_mul_cancel (by grind),by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]⟩

variable (d : Data N m r)
def S := 1+d.c
def W := 1-d.c
def B := d.S-d.t
include d in
theorem pn : 0<(N:Rat) := Rat.natCast_pos.mpr (by have := d.big;omega)
theorem pa : 0<d.A := small d.pn (by rw [d.area];grind)
theorem pc : 0<d.c := by
  have := Rat.natCast_pos.mpr (show 0<r by have := d.rem;omega)
  exact small d.pn (by rw [d.clip];grind)
theorem bounds : 11*d.c≤2 ∧ 11*d.A≤3 ∧ 3*d.c≤2*d.A := by
  have u : (11:Rat)≤N := Rat.natCast_le_natCast.mpr d.big
  have v : (r:Rat)≤2 := Rat.natCast_le_natCast.mpr (show r≤2 by have := d.rem;omega)
  have a := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt d.pc)
  have b := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt d.pa)
  have := d.area;have := d.clip
  exact ⟨by grind,by grind,Rat.le_of_mul_le_mul_right (by grind) d.pn⟩
theorem span : d.c<d.t ∧ d.t<1 := by
  have pc := d.pc
  have s := d.bounds
  have h := Rat.mul_lt_mul_of_pos_right (by grind : d.c<1) pc
  have t := d.tip
  have u : 0<1+d.c := by grind
  exact ⟨small u (by grind),small u (by grind)⟩

theorem weight : d.W=m*d.A := by
  have g := congrArg (fun z : Nat => (z:Rat)) d.cnt
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at g
  apply canc d.pn
  unfold W
  rw [Rat.mul_assoc,d.area]
  have := d.clip;grind

theorem law : Law N r d.A d.c d.S := by
  refine ⟨d.pn,d.pa,d.area,Rat.le_of_lt d.pc,d.clip,?_⟩
  have t := d.tip
  have := Rat.mul_lt_mul_of_pos_right d.span.1 (by have := d.pc;grind : 0<1+d.c)
  unfold S;grind

theorem emptyLaw : Law N 0 d.A 0 d.S :=
  ⟨d.pn,d.pa,d.area,by grind,by grind,by have := d.pa;grind⟩

theorem middle :
    2*d.B*d.S=2*((1+(m+r-2):Nat):Rat)*d.A+d.c^2 := by
  have u := d.cnt;have := d.rem;have := d.big
  have t : ((1+(m+r-2):Nat):Rat)+2*m+1=(N:Rat) := by
    rw [show 2*(m:Rat)=((2*m:Nat):Rat) by simp [Rat.natCast_mul],←Rat.natCast_add,←cast1]
    congr 1;omega
  have e := congrArg (fun x : Rat => x*d.A) t
  dsimp only at e
  have k := d.weight
  unfold W at k
  have := d.area;have := d.tip
  unfold B S;grind

theorem firstE :
    Reads (if r=1 then (N+1,N) else (N*N+N+2,N*(N+2))) (if r=1 then d.S else d.B) := by
  have p := d.pn;have c := d.pc;have v := d.span
  have w := d.clip
  split
  next hr =>
    have r1 : d.c*N=1 := w.trans (congrArg (fun t : Nat => (t:Rat)) hr)
    exact ⟨by unfold S;grind,p,by simp only [S,cast1];grind⟩
  next hr =>
    have eq : r=2 := by have := d.rem;omega
    have r2 : d.c*N=2 := w.trans (congrArg (fun t : Nat => (t:Rat)) eq)
    have ts : d.S*N=N+2 := by unfold S;grind
    refine ⟨by unfold B S;grind,?_,?_⟩
    · simp only [Rat.natCast_mul,cast2];exact Rat.mul_pos p (by grind)
    simp only [Rat.natCast_mul,cast2,Rat.natCast_add]
    have t : 2*d.S*d.t=2*d.A+d.c^2 := d.tip
    have e : 2*d.t*N*((N:Rat)+2)=6*N+4 := by
      calc
        _ = (2*d.S*d.t)*N*N := by rw [←ts];grind
        _ = 2*(d.A*N)*N+(d.c*N)^2 := by rw [t];grind
        _ = _ := by rw [d.area,r2];grind
    unfold B
    have h := congrArg (fun a : Rat => a*(N+2)) ts
    dsimp only at h;grind
#print axioms firstE
end Data
end Exact
