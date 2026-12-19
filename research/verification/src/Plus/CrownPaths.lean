import Plus.CrownContact
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Poly.Spectrum
variable {V R : Type} {p : Nat} {S D : Int} {a : Table V R}

/-- One focused path and the other paths in the same omitted direction.
    The translation pairing is the sum over the family. -/
structure Family (a : Table V R) (D : Int) (x : V) where
  rest : List V
  shift : V
  unit : a.integral x
  integer : ∀y∈rest,Lattice (a.k y y)
  translate : Lattice (a.k shift shift)
  sum : a.k x shift=a.k x x+total (a.k x) rest
  hits : ∀y∈rest,Overlap D (a.k x y)
  outside : EndSum D (a.k x shift)

def visited (a : Table V R) (D : Int) (x : V) := Nonempty (Family a D x)

theorem sumZero {f : V → Rat} {l : List V} (h : ∀x∈l,f x=0) : total f l=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [total,h.1,ih h.2];grind

theorem Counter.invisible (h : Counter a p S) (s : ¬a.flat)
    (r : 0≤D) (b : 2*D<(p:Int)) {x} (w : visited a D x) (i) : a.change x i=0 := by
  apply Classical.byContradiction;intro n
  obtain ⟨f⟩ := w
  have zero (y) (v : Lattice (a.k y y)) (e : EndSum D (a.k x y)) : a.k x y=0 :=
    short_zero (h.mixed n f.unit v (e.bound r).2) (e.bound r).1 b
  have outer := zero _ f.translate f.outside
  have all := sumZero (f:=a.k x) (l:=f.rest)
    (fun y m => zero y (f.integer y m) (f.hits y m).ends)
  have e := f.sum
  apply a.diagonal h.rank h.sym s n
  rw [outer,all] at e;grind

/-- For a branch, with its through direction omitted, the moving end
    sweeps the difference of the adjacent weights at unit speed.
    If the two banks have constant weight, only the run ends matter. -/
structure Network (a : Table V R) (D : Int) where
  branches : List (Jump D)
  branch : ∀j∈branches, ∃x i,visited a D x ∧
    (a.change x i=j.delta ∨ a.change x i= -j.delta)
  run : (∀j∈branches,j.left=j.right) → ∀i,
    (∀y,a.change y i=0) ∨
    ∃ (d : Rat) (lo hi : V → Rat), (∀y,a.change y i=d*(hi y-lo y)) ∧
      ∃x,visited a D x ∧ hi x≠lo x

theorem Network.detect (m : Network a D) (u : ¬a.flat) :
    ∃x i,visited a D x ∧ a.change x i≠0 := by
  apply Classical.byContradiction;intro h
  have z {x} (t : visited a D x) (i) : a.change x i=0 :=
    Classical.byContradiction fun w => h ⟨x,i,t,w⟩
  have eq : ∀j∈m.branches,j.left=j.right := by
    intro j v
    obtain ⟨x,i,t,e⟩ := m.branch j v
    have g := z t i
    unfold Jump.delta at e
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_sub] at e;grind
  apply u
  intro x y
  apply Classical.byContradiction;intro e
  obtain ⟨i,b⟩ := a.respond e
  rcases m.run eq i with f|⟨d,l,r,k,w,t,n⟩
  · exact b (f _)
  have j : d*(r w-l w)=0 := (k w).symm.trans (z t i)
  have zero := (Rat.mul_eq_zero.mp j).resolve_right (by grind)
  apply b
  rw [k,zero];grind

theorem Counter.forcedFlat (h : Counter a p S) (r : 0≤D) (b : 2*D<(p:Int))
    (m : Network a D) : a.flat := by
  apply Classical.byContradiction;intro u
  obtain ⟨x,i,t,n⟩ := m.detect u
  exact n (h.invisible u r b t i)
end Boundary36
