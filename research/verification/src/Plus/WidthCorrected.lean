import Plus.WidthCensus
open Mixed Poly.Spectrum
namespace Drift
set_option maxHeartbeats 1500000

/-- The doubled bound uses 2A for Mixed.area and A for determinant area.
The input is the incidence record, before any of the counting estimates. -/
theorem corrected {A : Rat} {U : List Star} {z : Census}
    {inside outside : List Flow} (l : 0<A)
    (h : ∀ s∈U, Star.Valid A s)
    (p : (U.flatMap Star.edges).Perm (inside.flatMap Flow.pair ++ outside))
    (q : z.Ok) (x : outside.length=z.count)
    (o : ∀ s∈z.ts, sides (C s) ∧ area s=2*A) :
    z.ts.length≤6+13*z.tri.length+9*z.quad.length+5*z.pent.length ∧
    2*(total energy U+total (fun s => H s^2) z.ts) ≤
      A*(96+205*z.tri.length+141*z.quad.length+80*z.pent.length) ∧
    A*(96+205*z.tri.length+141*z.quad.length+80*z.pent.length) ≤
      22*A*(6+10*z.tri.length+7*z.quad.length+4*z.pent.length) := by
  obtain ⟨a,b⟩ := census q
  obtain ⟨y,w⟩ := flux h p
  rw [x] at w
  have g := otherBound o
  have r := Rat.natCast_le_natCast.mpr b
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at r
  have j := Rat.mul_le_mul_of_nonneg_left r (Rat.le_of_lt l)
  refine ⟨a,by grind,?_⟩
  have f (n : Nat) : 0≤A*(n:Rat) :=
    Rat.mul_nonneg (Rat.le_of_lt l) Rat.natCast_nonneg
  have := f z.tri.length
  have := f z.quad.length
  have := f z.pent.length
  grind
#print axioms corrected
end Drift
