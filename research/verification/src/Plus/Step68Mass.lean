import Plus.Step68Quantile
import Plus.Step68Affine
namespace Mass68
open Cut68
set_option maxHeartbeats 1600000
variable {T : Type} {s : List T} {v : T → Rat} {a K δ ε η ν n E : Rat}

theorem reflectRight {x y z : Rat} (p : 0<z) (h : x*z≤y*z) : x≤y := by
  have := Rat.mul_lt_mul_right (a:=y) (b:=x) p;grind
theorem reflectLeft {x y z : Rat} (p : 0<z) (h : z*x≤z*y) : x≤y := by
  have := Rat.mul_lt_mul_left (a:=y) (b:=x) p;grind

theorem rearrange (b : 0<n)
    (lo : 6*(n*(1-δ-ε))*n^2-n*(4*n^2+3*n-1)≤6*(100*K^2*n^2)*E)
    (hi : 4*E≤77*n*δ+η) :
    2*n≤2*n*(5775*K^2+3)*δ+6*n*ε+150*K^2*η+3 := by
  have np := Rat.mul_pos b b
  have kp := Lean.Grind.OrderedRing.sq_nonneg (a:=K)
  have u := Rat.mul_nonneg kp (show 0≤n*n by grind)
  have t := Rat.mul_le_mul_of_nonneg_left hi (show 0≤150*K^2*n^2 by grind)
  apply reflectRight np
  grind

theorem fiveSeven (b : 0<s.length) (p : ∀ i∈s, 0≤v i) (c : CDF s v K δ ε)
    (hi : 4*tot s v≤77*s.length*δ+η) :
    let n := (s.length:Rat)
    2*n≤2*n*(5775*K^2+3)*δ+6*n*ε+150*K^2*η+3 :=
  rearrange (Rat.natCast_pos.mpr b) (combine p c) hi

-- The factor 4 converts the signed opposite-side difference into v.
-- f3 is zero in this application and the displayed energy bound is doubled.
theorem geometricBudget {q r : Rat} (b : 0<s.length)
    (p : ∀ i∈s, 0≤v i) (c : CDF s v K δ ε)
    (u : 0≤q) (w : 0≤r) (nonhex : q+r≤s.length*δ+ν)
    (energy : 8*tot s v≤96+141*q+80*r) :
    let n := (s.length:Rat)
    2*n≤2*n*(5775*K^2+3)*δ+6*n*ε+150*K^2*(77*ν+48)+3 :=
  fiveSeven (η:=77*ν+48) b p c (by grind)

theorem lowerFraction (b : 0<n) {err : Rat} (e : 0≤err)
    (h : 2*n≤2*n*(5775*K^2+3)*δ+2*n*err) :
    1/(5775*K^2+3) - err ≤ δ := by
  have k := Lean.Grind.OrderedRing.sq_nonneg (a:=K)
  have m : 0<5775*K^2+3 := by grind
  have g := reflectLeft (show 0<2*n by grind)
    (show 2*n*1≤2*n*((5775*K^2+3)*δ+err) by grind)
  have j := Rat.mul_nonneg k e
  have t : 1/(5775*K^2+3)*(5775*K^2+3)=1 := Rat.div_mul_cancel (by grind)
  apply reflectRight m
  rw [show (1/(5775*K^2+3)-err)*(5775*K^2+3) =
    1/(5775*K^2+3)*(5775*K^2+3)-err*(5775*K^2+3) by grind,t]
  grind

theorem effective {q r err : Rat} (b : 0<s.length) (p : ∀ i∈s, 0≤v i) (c : CDF s v K δ ε)
    (u : 0≤q) (w : 0≤r) (nonhex : q+r≤s.length*δ+ν)
    (energy : 8*tot s v≤96+141*q+80*r) (e : 0≤err)
    (cost : 6*s.length*ε+150*K^2*(77*ν+48)+3≤2*s.length*err) :
    1/(5775*K^2+3)-err≤δ := by
  have h := geometricBudget b p c u w nonhex energy
  dsimp only at h
  exact lowerFraction (Rat.natCast_pos.mpr b) e (by grind)

def tendsZero (r : Nat → Rat) := ∀ d : Rat, 0<d → ∃ N, ∀ j≥N, 0≤r j ∧ r j≤d
def lowerAsymptotic (k δ : Nat → Rat) :=
  ∀ d : Rat, 0<d → ∃ N, ∀ j≥N, 1/(5775*(k j)^2+3)-d≤δ j
theorem passage {k d err : Nat → Rat} (z : tendsZero err)
    (h : ∃ j₀, ∀ j≥j₀, 1/(5775*(k j)^2+3)-err j≤d j) :
    lowerAsymptotic k d := by
  intro ε p
  obtain ⟨n,a⟩ := z ε p
  obtain ⟨m,b⟩ := h
  refine ⟨n+m,?_⟩
  intro j u
  have := (a j (by omega)).2
  have := b j (by omega);grind
end Mass68
