import Plus.Run
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1600000
namespace Data
variable {N m r : Nat} (d : Data N m r)
def ell (_ : Data N m r) := m+r-1
def delta := d.c^2/2
def g := run d.A d.delta (if r=1 then d.S else d.B) d.ell
def D (_ : Data N m r) := 1/(m:Rat)
def u := run d.D 0 1 (m+1)
def v (j : Nat) := d.W*d.u j
def X (b : Bool) (j : Nat) := if (j%2=m%2 ↔ b=true) then d.u j else d.v j

theorem dp : 0<d.delta := by
  have := Rat.mul_pos d.pc d.pc
  have t := Rat.div_mul_cancel (a:=d.c^2) (b:=2) (by grind)
  unfold delta;grind
theorem de : 2*d.delta=d.c^2 := by
  unfold delta;rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
include d in
theorem nmin : 3≤m := by have := d.rem;have := d.big;have := d.cnt;omega
include d in
theorem mp : 0<(m:Rat) := Rat.natCast_pos.mpr (by have := d.nmin;omega)
theorem M : 0<d.D := by unfold D;rw [Rat.div_def];exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr d.mp)
theorem mD : d.D*m=1 := Rat.div_mul_cancel (by have := d.mp;grind)
theorem wp : 0<d.W := by have := d.span;unfold W;grind
theorem ws : d.W<1 := by have := d.pc;unfold W;grind
theorem WD : d.W*d.D=d.A := by rw [d.weight,show (m:Rat)*d.A*d.D=d.A*(d.D*m) by grind,d.mD];grind

theorem gLaw : Progress d.g d.A d.delta d.ell :=
  runLaw d.pa (Rat.le_of_lt d.dp) d.firstE.pos
theorem uLaw : Progress d.u d.D 0 (m+1) := runLaw d.M (by grind) (by grind)
theorem up {j : Nat} (l : 1≤j) (h : j≤m+1) : 0<d.u j := d.uLaw.pos j l h
theorem vp {j : Nat} (l : 1≤j) (h : j≤m+1) : 0<d.v j := Rat.mul_pos d.wp (d.up l h)
theorem vu {j : Nat} (l : 1≤j) (h : j≤m+1) : d.v j<d.u j := by
  have := Rat.mul_lt_mul_of_pos_right d.ws (d.up l h)
  unfold v;grind
theorem uTop : d.u (m+1)=1 := top _ _ _ _
theorem uStart : d.u m=1 := by
  have h := d.uLaw.product m (by have := d.nmin;omega) (by omega)
  rw [d.uTop] at h;have := d.mD;grind
theorem prodUV (j : Nat) (a : 1≤j) (l : j≤m) :
    d.u j*d.v (j+1)=j*d.A ∧ d.v j*d.u (j+1)=j*d.A := by
  have h := d.uLaw.product j a (by omega)
  rw [← d.WD]
  unfold v
  have q := congrArg (fun t : Rat => t*d.W) h
  dsimp only at q;grind

theorem xLaw (b : Bool) : Progress (d.X b) d.A 0 (m+1) := by
  constructor
  · intro j a h;unfold X;split
    · exact d.up a h
    · exact d.vp a h
  · intro j a h
    have p := d.prodUV j a (by omega)
    unfold X
    split <;> split <;> grind

theorem xStart (b : Bool) :
    Reads (if b then (1,1) else (3*m,N)) (d.X b m) := by
  cases b
  · have e : d.W*N=↑(3*m:Nat) := by
      rw [d.weight,Rat.mul_assoc,d.area,Rat.natCast_mul];simp;grind
    rw [show d.X false m=d.W by simp [X,v,d.uStart]]
    exact ⟨d.wp,d.pn,e⟩
  · rw [show d.X true m=1 by simp [X,d.uStart]]
    exact ⟨by grind,by change (0:Rat)<(↑(1:Nat):Rat);grind,by simp⟩

theorem goldMatch : Names (gold N m r) (descending d.g 1 (d.ell-1)) := by
  have z : d.ell=1+(m+r-2) := by unfold ell;have := d.nmin;omega
  have t : d.ell-1=m+r-2 := by omega
  rw [t]
  apply (matchPeel d.law d.gLaw.pos _ 1 (by omega) (m+r-2) (by omega) _).1
  · intro j hj h
    have := d.gLaw.product j hj h;have := d.de;grind
  · rw [←z]
    unfold g;rw [top]
    exact d.firstE
#print axioms goldMatch
end Data
end Exact
