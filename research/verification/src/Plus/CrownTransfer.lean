import Plus.CrownOuter
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Poly.Spectrum
variable {V R : Type} {a : Table V R} {p : Nat} {S D : Int}

/-- The path and frame data are local incidence certificates. None of
    them references rank, the prime or the conclusion about S. -/
structure Resolved (a : Table V R) (D : Int) : Prop where
  sym : a.symmetric
  paths : Nonempty (Network a D)
  frame : Around a

theorem Resolved.obstruction (h : Resolved a D) (hp : Poly.IsPrime p) (l : 11≤p)
    (m : a.totalLaw p S) (r : 0≤D) (b : 2*D<(p:Int))
    (k : a.smallRank) : (p:Int)∣S := by
  apply Classical.byContradiction;intro n
  have c : Counter a p S := ⟨hp,l,m,h.sym,k,n⟩
  obtain ⟨g⟩ := h.paths
  have f := c.forcedFlat r b g
  exact c.nonintegral.elim (fun w => w (h.frame.whole f)) (fun w => w f)

theorem equalMass (l : List Int) (A : Rat) (h : (p:Rat)*A=6) :
    (p:Rat)*total (fun i : Int => (i:Rat)*A) l=6*((l.sum:Int):Rat) := by
  induction l with
  | nil => rw [total,List.sum_nil];grind
  | cons i l ih =>
    rw [total,List.sum_cons,Rat.intCast_add]
    have u : (p:Rat)*((i:Rat)*A)=6*i := by
      rw [show (p:Rat)*((i:Rat)*A)=(p*A)*i by grind,h]
    grind

theorem Resolved.weighted (h : Resolved a D) (hp : Poly.IsPrime p) (l : 11≤p)
    (weights : List Int) (A : Rat) (area : (p:Rat)*A=6)
    (glue : total (fun i : Int => (i:Rat)*A) weights =
      a.k a.actual a.actual+2*a.r a.actual+a.fixed)
    (r : 0≤D) (b : 2*D<(p:Int)) (k : a.smallRank) : (p:Int)∣weights.sum :=
  h.obstruction hp l (by unfold Table.totalLaw;rw [←glue,equalMass _ _ area]) r b k

/-- For a nonempty proper indicator the response has a nonzero
    2-by-2 minor, including when some individual rows vanish. -/
theorem Resolved.indicator (h : Resolved a 1) (hp : Poly.IsPrime p) (l : 11≤p)
    (m : a.totalLaw p S) (left : 0<S) (right : S<p) :
    ∃x y i j,a.change x i*a.change y j≠a.change y i*a.change x j := by
  apply Classical.byContradiction
  intro e
  exact Narrow.interval left right (h.obstruction hp l m (by decide) (by omega)
    (fun x y i j => Classical.byContradiction (fun z => e ⟨x,y,i,j,z⟩)))
end Boundary36
