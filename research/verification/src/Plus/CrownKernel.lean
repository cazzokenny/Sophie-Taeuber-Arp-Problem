import Plus.CrownLoads
open Std Lean.Grind Perim08 Boundary36 Poly.Spectrum LinearProof
namespace Cut08
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J T R : Type}

structure Fits (g : Plan I J T R) (a : Table (Load I J) R) : Prop where
  linear : ∀ x y t i,a.change (plus x t y) i=a.change x i+t*a.change y i
  onlyU : ∀x : Load I J,x none=0 → ∀j∈g.sideJ,g.U x j=g.U (combine 0 (left x) (fun _ => 0)) j
  onlyV : ∀x : Load I J,x none=0 → ∀i∈g.sideI,g.V x i=g.V (combine 0 (fun _ => 0) (right x)) i
  zeroU : ∀x,∀j∈g.sideJ,stationary (g.actual j) (g.U x j)
  zeroV : ∀x,∀i∈g.sideI,stationary (g.actual i) (g.V x i)
  disk : ∀x,mass g.sideI (g.U x)+mass g.sideJ (g.U x)=6*(x none)^2
  edges : ∀x i,a.change x i=g.bu x i+g.bv x i
  fixed : ∀x : Load I J,x none=0 → ∀i,g.bu x i+flow g.sideJ g.bank (g.U x) i=0
  areaU : ∀x,evalRow a.columns (g.posU x) (g.bu x)=mass g.sideI (g.U x)
  areaV : ∀x,evalRow a.columns (g.posV x) (g.bv x)=mass g.sideI (g.V x)
  sym : ∀x,evalRow a.columns (g.posU x) (g.bv x)=evalRow a.columns (g.posV x) (g.bu x)

variable {g : Plan I J T R} {a : Table (Load I J) R}

theorem Fits.balance (m : Fits g a) {x} (z : ∀i,a.change x i=0) :
    mass g.sideI (g.U x)=mass g.sideI (g.V x) := by
  have u := rowNil a.columns (g.posU x) _ z
  have v := rowNil a.columns (g.posV x) _ z
  rw [rowAdd _ _ _ _ _ (m.edges x),m.areaU,m.sym] at u
  rw [rowAdd _ _ _ _ _ (m.edges x),m.areaV] at v
  grind

theorem Fits.kernel (m : Fits g a) (x : Load I J) :
    (∀i,a.change x i=0) ↔ x none=0 ∧ g.cNull (left x) ∧ g.dNull (right x) := by
  constructor
  · intro e
    have u := m.balance e
    have w := m.disk x
    obtain ⟨v,h⟩ := unpaid _ _ _ (m.zeroU x)
    obtain ⟨k,b⟩ := unpaid _ _ _ (m.zeroV x)
    have t := OrderedRing.sq_nonneg (a:=x none)
    have z : x none=0 := by
      apply Classical.byContradiction;intro n
      have := OrderedRing.sq_pos n;grind
    refine ⟨z,?_,?_⟩
    · intro j y;rw [←m.onlyU x z j y];exact h (by grind) j y
    intro i y;rw [←m.onlyV x z i y];exact b (by grind) i y
  rintro ⟨z,f,d⟩
  have l : frozen g.sideJ (g.U x) := by
    intro j y;rw [m.onlyU x z j y];exact f j y
  have r : frozen g.sideI (g.V x) := by
    intro i y;rw [m.onlyV x z i y];exact d i y
  intro i
  have u := m.fixed x z i
  rw [noFlow _ l] at u
  rw [m.edges,Plan.bv,noFlow _ r];exact u
end Cut08
