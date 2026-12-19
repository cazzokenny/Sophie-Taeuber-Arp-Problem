import Plus.PrimeCert
open Poly
namespace Thin.Cert
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem basePrime : IsPrime 6883 := by
  have a : (List.range 6883).all (fun i => decide (i≤1 ∨ 6883%i≠0)) = true := by decide +kernel
  refine ⟨by decide,?_⟩
  intro i l k
  have := List.all_eq_true.mp a i (List.mem_range.mpr k)
  simp at this;omega

theorem aPrime : IsPrime 41299 :=
  certify _ _ 64 basePrime (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
theorem bPrime : IsPrime 495589 :=
  certify _ _ 4096 aPrime (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
theorem cPrime : IsPrime 737436433 :=
  certify _ _ 552963630 bPrime (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
theorem primeP : IsPrime 119989756886297 :=
  certify _ _ 104892922751503 cPrime (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms primeP
end Thin.Cert
