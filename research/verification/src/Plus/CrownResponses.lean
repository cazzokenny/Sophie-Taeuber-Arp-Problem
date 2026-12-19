import Plus.CrownPole
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Poly.Spectrum
variable {V R : Type}
/-- V indexes fixed-frame motions, including actual minus the unit frame.
    R contains the directed supports, with the outer six kept separate. -/
structure Table (V R : Type) where
  columns : List R
  pos : V → R → Rat
  change : V → R → Rat
  frame : R → Rat
  actual : V
  fixed : Int

variable (a : Table V R)
def Table.pair (f : R → Rat) (y : V) :=
  total (fun i => f i*a.change y i) a.columns
def Table.k (x y : V) := a.pair (a.pos x) y
def Table.r (x : V) := a.pair a.frame x
def Table.flat := ∀x y,a.k x y=0
def Table.symmetric := ∀x y,a.k x y=a.k y x
def Table.totalLaw (p : Nat) (S : Int) :=
  6*(S:Rat)=p*(a.k a.actual a.actual+2*a.r a.actual+a.fixed)
def Table.smallRank :=
  ∀x y i j, a.change x i*a.change y j=a.change y i*a.change x j
def Table.integral (x : V) := Lattice (a.k x x) ∧ Lattice (a.r x)

theorem Table.factor (h : a.smallRank) (x : V) {i : R} (n : a.change x i≠0)
    (y : V) : ∃t : Rat,∀f,a.pair f y=t*a.pair f x := by
  let t := a.change y i*(a.change x i)⁻¹
  have c (j) : a.change y j=t*a.change x j := by
    have z := Field.inv_mul_cancel n
    have m := h x y i j
    calc
      _ = ((a.change x i)⁻¹*a.change x i)*a.change y j := by rw [z];grind
      _ = (a.change x i)⁻¹*(a.change x i*a.change y j) := by grind
      _ = _ := by rw [m];unfold t;grind
  refine ⟨t,?_⟩
  intro f;unfold pair
  induction a.columns with
  | nil => rw [total,total];grind
  | cons j l ih => rw [total,total,c j,ih];grind

theorem Table.respond {x y : V} (m : a.k x y≠0) : ∃i,a.change y i≠0 := by
  apply Classical.byContradiction
  intro e
  have q (i) : a.change y i=0 := Classical.byContradiction (fun g => e ⟨i,g⟩)
  apply m
  unfold k pair
  induction a.columns with
  | nil => rfl
  | cons i l ih => rw [total,q,ih];grind

theorem Table.diagonal (h : a.smallRank) (s : a.symmetric) (u : ¬a.flat)
    {x : V} {i} (n : a.change x i≠0) : a.k x x≠0 := by
  intro z;apply u
  intro y w
  obtain ⟨t,f⟩ := a.factor h _ n y
  obtain ⟨r,g⟩ := a.factor h _ n w
  calc
    _ = r*a.k y x := g _
    _ = r*(t*a.k x x) := by rw [s y x,show a.k x y=t*a.k x x from f _]
    _ = 0 := by rw [z];grind
end Boundary36
