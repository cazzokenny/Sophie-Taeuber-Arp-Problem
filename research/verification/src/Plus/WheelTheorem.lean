import Plus.WheelFibres

namespace Wheel12
open Peel
set_option maxHeartbeats 2200000
/-- Spoke deleted. All rim energies are a and all remaining spokes have energy b. -/
structure Spokes (n : Nat) (a b : Rat) (x : Nat → Rat) : Prop where
  one : x 0=1
  last : x n=1
  nonzero : ∀ i, 0<i → i<n → x i≠0
  edge : ∀ i, i<n → x (i+1)≠x i
  balance : ∀ i, i+1<n →
    a/(x (i+1)-x i)+b/x (i+1)+a/(x (i+1)-x (i+2))=0

theorem equation {a b x y z : Rat} (p : a≠0) (h : y≠0)
    (_l : y≠x) (t : z≠y) :
    a/(y-x)+b/y+a/(y-z)=0 ↔ y/(y-x)+b/a=y/(z-y) := by
  have i := Rat.mul_inv_cancel a p
  have j := Rat.mul_inv_cancel y h
  have k := Rat.mul_inv_cancel (y-z) (by grind)
  have v := Rat.mul_inv_cancel (z-y) (by grind)
  have o : (y-z)⁻¹= -(z-y)⁻¹ := by grind
  simp only [Rat.div_def,o]
  have r : y * (a*(y-x)⁻¹+b*y⁻¹+a* -(z-y)⁻¹)=a*(y*(y-x)⁻¹+b*a⁻¹-y*(z-y)⁻¹) := by grind
  grind

variable {n m : Nat} {x : Nat → Rat} {a b : Rat}

theorem weighted (p : 0<a) : Spokes n a b x ↔ Cycle n (b/a) x ∧ x 0=1 := by
  constructor
  · intro s
    refine ⟨⟨s.last.trans s.one.symm,?_,s.edge,?_⟩,s.one⟩
    · intro i l
      by_cases k : i=0
      · rw [k,s.one];decide
      by_cases k' : i=n
      · rw [k',s.last];decide
      exact s.nonzero i (by omega) (by omega)
    · intro i h
      exact (equation (by grind) (s.nonzero _ (by omega) h) (s.edge i (by omega))
        (s.edge (i+1) h)).mp (s.balance i h)
  · rintro ⟨s,one⟩
    refine ⟨one,s.closed.trans one,fun i _ h => s.nonzero i (by omega),s.edge,?_⟩
    intro i h
    exact (equation (by grind) (s.nonzero (i+1) (by omega)) (s.edge i (by omega))
      (s.edge (i+1) h)).mpr (s.balance i h)

theorem positiveRatio (p : 0<a) (q : 0<b) : 0<b/a := by
  have t := Rat.div_mul_cancel (a:=b) (by grind : a≠0)
  apply Rat.lt_of_mul_lt_mul_right (c:=a) _ (by grind); grind

theorem weightedCriterion (p : 0<a) (q : 0<b) (o : Odd (b/a)) (k : 3≤n) :
    (∃ x, Spokes n a b x) ↔ n%2=0 := by
  simp only [weighted p]
  exact spokeCriterion (by omega) (positiveRatio p q) o

theorem weightedReflection (p : 0<a) (q : 0<b) (o : Odd (b/a)) (k : 3≤m+m)
    (s : Spokes (m+m) a b x) {i j : Nat} (h : i+j=m+m) :
    x i=level (b/a) m i ∧ x i=x j ∧ (0<i → i<m+m → 0<x i ∧ x i<1) := by
  have pos := positiveRatio p q
  have t := (weighted p).mp s
  have r := spokeUnique t.1 pos o (by omega) t.2 h
  refine ⟨r.1,r.2,?_⟩
  intro l u
  have v : ∀ k, 0<k → k≤m → 0<level (b/a) m k ∧ level (b/a) m k<1 := by
    intro k y w
    exact ⟨positiveLevel pos w,lessLevel pos y w⟩
  by_cases z : i≤m
  · rw [r.1];exact v i l z
  · rw [r.1,mirrored pos h];exact v j (by omega) (by omega)

/-- Theorem C for the two unit-energy boundary problems. -/
theorem unitWheels (h : 3≤n) :
    ((∃ x, Spokes n 1 1 x) ↔ n%2=0) ∧ ((∃ u, Rim n u) ↔ n%2=0) ∧
    ∀ m, n=m+m →
      (∀ x, Spokes n 1 1 x → (∀ i, i≤n → x i=level 1 m i) ∧ Counts m (spokeDrop n x)) ∧
      (∀ u, Rim n u → (∀ i, i<n → u i=rimModel m i) ∧ Counts m (rimDrop n u)) := by
  have a : (1:Rat)/1=1 := by exact asInv (by exact Rat.one_mul 1)
  refine ⟨weightedCriterion (by decide) (by decide) (by rw [a];exact oddOne) h,
    rimCriterion (by omega),?_⟩
  rintro m rfl
  constructor
  · intro x s
    have t := (weighted (by decide : (0:Rat)<1)).mp s
    rw [a] at t
    exact ⟨fun i l => (spokeUnique t.1 (by decide) oddOne (by omega) t.2
      (show i+(m+m-i)=m+m by omega)).1,spokeCounts t.1 t.2 (by omega)⟩
  · intro u s
    exact ⟨fun _ l => rimUnique s (by omega) l,rimCounts s (by omega)⟩
end Wheel12
