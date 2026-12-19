import Plus.CrownResponses
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {V R : Type} {p : Nat} {S : Int} {a : Table V R}

structure Counter (a : Table V R) (p : Nat) (S : Int) : Prop where
  prime : Poly.IsPrime p
  large : 11≤p
  mass : a.totalLaw p S
  sym : a.symmetric
  rank : a.smallRank
  notDiv : ¬(p:Int)∣S

variable (h : Counter a p S)
include h

theorem Counter.diag {x : V} {i} (n : a.change x i≠0) (u : a.integral x) :
    multiple p (a.k x x) := by
  obtain ⟨⟨j,z⟩,b,e⟩ := u
  obtain ⟨t,f⟩ := a.factor h.rank _ n a.actual
  have g : a.k a.actual a.actual=t^2*a.k x x := by
    calc
      _ = t*a.k a.actual x := f _
      _ = t*(t*a.k x x) := by rw [h.sym a.actual x,show a.k x a.actual=t*a.k x x from f _]
      _ = _ := by grind
  have r : a.r a.actual=t*a.r x := f _
  have l := h.mass
  unfold Table.totalLaw at l
  rw [r,g,e,z] at l
  exact ⟨j,z,pole (b:=b) (c:=a.fixed) h.prime h.large h.notDiv t (by grind)⟩

theorem Counter.mixed {x y : V} {i} (n : a.change x i≠0) (u : a.integral x)
    (v : Lattice (a.k y y)) (w : Lattice (a.k x y)) : multiple p (a.k x y) := by
  obtain ⟨j,z,d⟩ := h.diag n u
  obtain ⟨k,b⟩ := v
  obtain ⟨l,c⟩ := w
  obtain ⟨t,f⟩ := a.factor h.rank _ n y
  have q : a.k x y=t*a.k x x := f _
  have r : a.k y y=t*a.k y x := f _
  rw [h.sym y x] at r
  have e : l^2=j*k := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_pow,Rat.intCast_mul,←c,←z,←b,r,q];grind
  refine ⟨l,c,?_⟩
  apply Classical.byContradiction;intro g
  apply Zig.noSq h.prime g;rw [e]
  exact Int.dvd_mul_of_dvd_left d

theorem Counter.nonintegral : ¬Lattice (a.r a.actual+a.fixed) ∨ ¬a.flat := by
  apply Classical.byContradiction;intro e
  have g : Lattice (a.r a.actual+a.fixed) :=
    Classical.byContradiction fun k => e (.inl k)
  have z : a.flat := Classical.byContradiction fun k => e (.inr k)
  obtain ⟨j,b⟩ := g
  have l := h.mass
  unfold Table.totalLaw at l
  rw [z] at l
  have m : (p:Int)∣6*S := by
    refine ⟨2*j-a.fixed,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast,Rat.intCast_sub,←b]
    grind
  have k := h.large
  exact h.notDiv (Zig.remove h.prime (Narrow.interval (by decide) (by omega)) m)
end Boundary36
