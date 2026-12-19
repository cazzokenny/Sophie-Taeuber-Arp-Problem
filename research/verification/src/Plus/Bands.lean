import Plus.Tracks
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1500000
theorem leScale {x y s : Rat} (h : 0<s) (e : x*s≤y*s) : x≤y :=
  Rat.le_of_mul_le_mul_right e h
theorem widen {g k a b z : Rat} (pos : 0<a) (p : 0<z) (q : 0<k)
    (ab : a≤b) (e : g*b≤k*(b+z)) : g*a≤k*(a+z) := by
  have u := Rat.mul_pos q p
  by_cases t : g≤k
  · have := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt pos);grind
  have := Rat.mul_le_mul_of_nonneg_right ab (show 0≤g-k by grind)
  grind

theorem push {g h k l a b z : Rat} (pl : 0<l) (ph : 0<h) (pk : 0<k)
    (pa : 0<a) (pz : 0<z) (ab : a≤b)
    (p : g*h=a+z) (q : k*l=a) (lower : l≤h) (upper : h*b≤l*(b+z)) :
    k≤g ∧ g*a≤k*(a+z) := by
  have v := widen pa pz pl ab upper
  have c := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt pk)
  have d := Rat.mul_le_mul_of_nonneg_left lower (Rat.le_of_lt pk)
  have gp : 0<g := small ph (by grind)
  have t := Rat.mul_le_mul_of_nonneg_right d (Rat.le_of_lt gp)
  have q1 := congrArg (fun x : Rat => x*(a+z)) q
  have q2 := congrArg (fun x : Rat => x*k) p
  dsimp only at q1 q2
  constructor
  · apply leScale ph;apply leScale pa
    calc
      _ = k*(h*a) := by grind
      _ ≤ _ := c
      _ = (g*h)*a := by rw [←Rat.mul_assoc,q,p];grind
  · calc
      _ = k*l*g := by rw [q];grind
      _ ≤ _ := t
      _ = _ := by rw [Rat.mul_assoc,Rat.mul_comm h g,p]

namespace Data
variable {N m r : Nat} (d : Data N m r)
def Q := if r=1 then d.S else d.B
def rate (j : Nat) := if j%2=0 then d.Q else d.W/d.Q
def F := 1+d.delta/(2*d.A)
def refSide (j : Nat) := d.rate j*d.u j

theorem qp : 0<d.Q := d.firstE.pos
theorem fp : 1<d.F := by
  have := Rat.mul_pos d.dp (Rat.inv_pos.mpr (by have := d.pa;grind : 0<2*d.A))
  unfold F;rw [Rat.div_def];grind
theorem rp (j : Nat) : 0<d.rate j := by
  unfold rate;split
  · exact d.qp
  · rw [Rat.div_def];exact Rat.mul_pos d.wp (Rat.inv_pos.mpr d.qp)
theorem cap {j : Nat} (hi : j≤d.ell) : j≤m+1 := by unfold ell at hi;have := d.rem;omega
theorem sidePos {j : Nat} (l : 1≤j) (k : j≤d.ell) : 0<d.refSide j :=
  Rat.mul_pos (d.rp _) (d.up l (d.cap k))
theorem rates (j : Nat) : d.rate j*d.rate (j+1)=d.W := by
  have z := Rat.div_mul_cancel (a:=d.W) (b:=d.Q) (by have := d.qp;grind)
  unfold rate;split <;> split <;> grind

theorem refProd (j : Nat) (l : 1≤j) (k : j<d.ell) :
    d.refSide j*d.refSide (j+1)=j*d.A := by
  have u := d.cap (j:=j+1) k
  have v := d.uLaw.product j l (by omega)
  unfold refSide
  rw [show d.rate j*d.u j*(d.rate (j+1)*d.u (j+1))=
    d.rate j*d.rate (j+1)*(d.u j*d.u (j+1)) by grind,d.rates,v,←d.WD];grind

theorem compare (odd : N%2=1) (j : Nat) (l : 2≤j) (k : j≤d.ell) :
    d.refSide j≤d.g j ∧ d.g j≤d.refSide j*d.F := by
  have pa := d.pa;have pz := d.dp
  have h (i : Nat) (a : 2≤i) (b : i≤d.ell) :
      d.refSide i≤d.g i ∧ d.g i*(i*d.A)≤d.refSide i*(i*d.A+d.delta) := by
    refine descend (P:=fun i => d.refSide i≤d.g i ∧ d.g i*(i*d.A)≤d.refSide i*(i*d.A+d.delta)) ?_ ?_ a b
    · have op : d.ell%2=0 := by unfold ell;have := d.cnt;have := d.rem;omega
      have eq : d.u d.ell=1 := by
        rcases d.rem with r|r
        · rw [show d.ell=m by unfold ell;omega];exact d.uStart
        · rw [show d.ell=m+1 by unfold ell;omega];exact d.uTop
      have m0 : d.refSide d.ell=d.g d.ell := by
        unfold refSide rate g;rw [if_pos op,eq,top];unfold Q;grind
      have := Rat.mul_pos (d.sidePos (j:=d.ell) (by omega) (by omega)) pz
      dsimp only;rw [←m0];grind
    · intro n p q ih
      have z := d.gLaw.product n (by omega) q
      have y := d.refProd n (by omega) q
      have r := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<n by omega)) pa
      exact push (d.sidePos (j:=n+1) (by omega) q) (d.gLaw.pos (n+1) (by omega) q)
        (d.sidePos (j:=n) (by omega) (by omega)) r pz
        (by rw [cast1];grind) z y ih.1 ih.2
  have v := h j l k
  have u := d.sidePos (j:=j) (by omega) k
  have e : (2:Rat)≤j := Rat.natCast_le_natCast.mpr l
  have m0 := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt pa)
  have t := widen (by grind) pz u m0 v.2
  refine ⟨v.1,leScale (show 0<2*d.A by grind) ?_⟩
  rw [Rat.mul_assoc (d.refSide j),show d.F*(2*d.A)=2*d.A+d.delta by
    unfold F;rw [Rat.add_mul,Rat.div_mul_cancel (by grind)];grind]
  exact t
#print axioms compare
end Data
end Exact
