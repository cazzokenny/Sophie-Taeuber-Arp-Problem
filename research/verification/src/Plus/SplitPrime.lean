import Plus.PrimeP
open Poly Thin.Cert
namespace Split20
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

/-- The second prime in Study 20.14. Each witness has the required
order modulo every prime divisor, via the previous certificate checker. -/
theorem prime367 : IsPrime 367 := by
  have a : (List.range 367).all (fun i => decide (i≤1 ∨ 367%i≠0)) = true := by decide +kernel
  refine ⟨by decide,?_⟩
  intro i l k
  have := List.all_eq_true.mp a i (List.mem_range.mpr k)
  simp at this;omega

theorem prime6607 : IsPrime 6607 :=
  certify _ _ 4471 prime367 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime634273 : IsPrime 634273 :=
  certify _ _ 365724 prime6607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime974243329 : IsPrime 974243329 :=
  certify _ _ 695715484 prime634273 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem primeQ : IsPrime 119989756886299 :=
  certify _ _ 16817172264040 prime974243329 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

def choices (m : Nat) := Fin ((m-1)/2)
def left {m : Nat} (i : choices m) := 2*i.val+2
def right {m : Nat} (i : choices m) := m+2-left i

theorem size {p : Nat} (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p) :
    3≤p/3 ∧ p=3*(p/3)+2 ∧ p/3%2=1 := by
  have := hp.2 3 (by decide) (by omega)
  have := hq.2 3 (by decide) (by omega)
  have := hp.2 2 (by decide) (by omega)
  omega

theorem ranges {m : Nat} (odd : m%2=1) (i : choices m) :
    2≤left i ∧ left i<m ∧ left i%2=0 ∧ 3≤right i ∧ right i≤m ∧
    right i%2=1 ∧ left i+right i=m+2 := by
  have := i.isLt
  unfold right left
  omega

theorem allChoices {m j : Nat} (l : 2≤j) (b : j<m) (e : j%2=0) :
    ∃ i : choices m, left i=j := by
  refine ⟨⟨j/2-1,by omega⟩,?_⟩
  unfold left;dsimp;omega

theorem identify {m : Nat} (odd : m%2=1) (i j : choices m)
    (u : left i=left j ∨ left i=right j) : i=j := by
  have a := ranges odd i
  have b := ranges odd j
  apply Fin.ext
  unfold left at *
  omega

/-- Counts admissible split parameters. The tiling and inequivalence
steps must still be supplied to turn this into a count of partitions. -/
theorem studyPrimes : IsPrime 119989756886297 ∧ IsPrime (119989756886297+2) ∧
    (119989756886297/3-1)/2=19998292814382 :=
  ⟨primeP,primeQ,by decide⟩
end Split20
