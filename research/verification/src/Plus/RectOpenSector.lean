import Plus.RectReopen
open Contact Poly Peel
namespace Rect.Census
open Slope
set_option maxHeartbeats 3000000
set_option maxRecDepth 4200
namespace Input
def base (r : Input) : Rat := 12*r.k/P0
def height (r : Input) : Rat := 1/(4*(r.k:Rat))
def delta0 (r : Input) : Rat := 24*(r.k:Rat)^2/P0
def u1 (r : Input) := r.W/r.base
def v1 (r : Input) := r.H/r.height
def s1 (r : Input) := r.S/r.base
def t1 (r : Input) := r.T/r.height
def whole (r : Input) : Bool := decide (
  r.k<P0 ∧ r.base*r.height=A ∧ 2*r.delta0*r.height=r.base ∧
  (r.k+r.delta0)*r.height=1/4+r.base/2 ∧ 0<r.delta0 ∧ r.delta0<1 ∧
  0<r.s1 ∧ r.s1<r.u1 ∧ r.u1<1 ∧ 0<r.t1 ∧ r.t1+2*r.delta0*r.s1<r.v1 ∧
  r.u1*r.v1=3 ∧ (r.u1-r.s1)*r.t1=1 ∧
  P0.Coprime r.v1.den ∧ P0∣r.t1.den)
end Input
theorem wholeTable : data.all Input.whole=true := by decide +kernel

/-- The two fixed pieces enter as their union, with the internal edge
cancelled. Columns are taken at every abscissa in sector coordinates.
The marked tile i can also be a parallelogram. Everything else is a
unit parallelogram in one of the two frames with vertical sides. -/
theorem sectorExtension (r : Input) (a : r∈data) (i : Slope.Tile) (xs ys : List Box)
    (h : proper xs) (n : xs.length+ys.length+3=r.k)
    (w : Columns r.k r.delta0 i
      (corner r.s1 r.v1::cap r.s1 r.t1 r.u1 r.v1::xs) ys) :
    gap r.u1 r.s1 r.t1∈xs := by
  have z := List.all_eq_true.mp wholeTable r a
  unfold Input.whole at z
  obtain ⟨k,_,_,_,_,_,_,lt,_,_,_,area,j,cp,b⟩ := of_decide_eq_true z
  have l : xs.length<P0 := by omega
  exact forceGap Thin.Cert.primeP h l (readCorner w) area j lt
    ⟨r.v1.den,r.v1.den_pos,cp,_,O.reduced _⟩ (fun u => integralDen _ u b)
#print axioms sectorExtension
end Rect.Census
