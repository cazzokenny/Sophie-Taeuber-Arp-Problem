import Plus.StepSelMesh
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {R : Type} [CommRing R] [Domain R]

theorem castNZ (R : Type) [CommRing R] [Domain R] {d : Int} (h : d≠0) :
    (d:R)≠0 := fun e => h (Domain.inj (R:=R) (by grind))

theorem sqZero {x : R} (h : x*x=0) : x=0 :=
  (noZero h).elim id id

namespace Arch
open Frac
theorem positiveRoot {r : Rat} (l : 0<r) : ∃ x : Complete,x*x=scalar r := by
  obtain ⟨s,b⟩ := rootStream l
  have a := s.cauchy.add meshZero
  have w := a.mul a
  refine ⟨real s,?_⟩
  rw [mul]
  apply eq.mpr
  intro e k
  obtain ⟨N,f⟩ := w e k
  refine ⟨N,fun m n i _ => ?_⟩
  have h := f m m i i
  have g := b m
  change Near (s.val m*s.val m) r e
  dsimp only [constant] at h
  unfold Near at h ⊢;grind

theorem square {a : Int} (l : 0<a) : ∃ x : Real,x*x=(a:Real) := by
  obtain ⟨x,h⟩ := positiveRoot (r:=a) (by simpa using Rat.intCast_lt_intCast.mpr l)
  exact ⟨incl x,by rw [← incM,h];rfl⟩

theorem realise {a b : Int} (l : 0<a*b) :
    ∃ x : Real,(a:Real)*(x*x)=(b:Real) := by
  obtain ⟨y,h⟩ := square l
  have w := castNZ Real (d:=a) (by intro k;rw [k] at l;grind)
  obtain ⟨x,e⟩ := solveK w y
  exact ⟨x,cancel w (by rw [←e] at h;grind)⟩

theorem ratSq (x : Rat) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (by grind : 0≤ -x) (by grind : 0≤ -x)
  grind

theorem zeroFirst {x y z : Complete} (k : x*x+y*y+z*z=0) : x=0 := by
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  obtain ⟨c,rfl⟩ := rep z
  apply Classical.byContradiction; intro w
  obtain ⟨r,N,l,f⟩ := away w
  change real (sum (sum (product a a) (product b b)) (product c c))=scalar 0 at k
  have p := Rat.mul_pos l l
  obtain ⟨M,g⟩ := eq.mp k (r*r) p
  let n := N+M
  have t := gap l l (f n (by unfold n;omega)) (f n (by unfold n;omega))
  have h := g n n (by unfold n;omega) (by unfold n;omega)
  dsimp only [sum,product,constant] at h
  have := ratSq (a.val n);have := ratSq (b.val n);have := ratSq (c.val n)
  unfold Near at t h;grind

theorem zeroThree {x y z : Complete} (k : x*x+y*y+z*z=0) : x=0 ∧ y=0 ∧ z=0 :=
  ⟨zeroFirst k,zeroFirst (y:=z) (z:=x) (by grind),zeroFirst (y:=x) (z:=y) (by grind)⟩

end Arch
end Sel05
