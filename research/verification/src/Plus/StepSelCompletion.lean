import Plus.StepSelCauchy
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

namespace Arch
instance : CommRing Complete := by
  apply makeRing
  · intro x y z
    obtain ⟨_,rfl⟩ := rep x
    obtain ⟨_,rfl⟩ := rep y
    obtain ⟨_,rfl⟩ := rep z
    simp only [add];apply pointwise;intro i;dsimp only [sum];grind
  · intro x y
    obtain ⟨_,rfl⟩ := rep x
    obtain ⟨_,rfl⟩ := rep y
    simp only [add];apply pointwise;intro i;dsimp only [sum];grind
  · intro x
    obtain ⟨_,rfl⟩ := rep x
    simp only [cast,add];apply pointwise;intro i;dsimp only [constant,sum];grind
  · intro x
    obtain ⟨_,rfl⟩ := rep x
    simp only [cast,add,neg];apply pointwise;intro i;dsimp only [constant,sum,negative];grind
  · intro x y z
    obtain ⟨_,rfl⟩ := rep x
    obtain ⟨_,rfl⟩ := rep y
    obtain ⟨_,rfl⟩ := rep z
    simp only [mul];apply pointwise;intro i;dsimp only [product];grind
  · intro x y
    obtain ⟨_,rfl⟩ := rep x
    obtain ⟨_,rfl⟩ := rep y
    simp only [mul];apply pointwise;intro i;dsimp only [product];grind
  · intro x
    obtain ⟨_,rfl⟩ := rep x
    simp only [cast,mul];apply pointwise;intro i;dsimp only [constant,product];grind
  · intro x
    obtain ⟨_,rfl⟩ := rep x
    simp only [cast,mul];apply pointwise;intro i;dsimp only [constant,product];grind
  · intro x y z
    obtain ⟨_,rfl⟩ := rep x
    obtain ⟨_,rfl⟩ := rep y
    obtain ⟨_,rfl⟩ := rep z
    simp only [add,mul];apply pointwise;intro i;dsimp only [sum,product];grind
  · intro n
    simp only [cast,add];apply pointwise;intro i;dsimp only [constant,sum];grind
  · intro n
    simp only [cast,neg];apply pointwise;intro i;dsimp only [constant,negative];grind

theorem scalarInj {a b : Rat} (e : scalar a=scalar b) : a=b := by
  have h : ∀ r : Rat, 0<r → Near a b r := by
    intro r l
    obtain ⟨N,w⟩ := eq.mp e r l
    exact w N N (Nat.le_refl _) (Nat.le_refl _)
  by_cases l : a<b
  · have := h (b-a) (by grind);unfold Near at *;grind
  by_cases k : b<a
  · have := h (a-b) (by grind);unfold Near at *;grind
  grind

theorem away {s : Sequence} (k : real s≠0) :
    ∃ (r : Rat) (N : Nat),0<r ∧ ∀ n,N≤n → ¬Near (s.val n) 0 r := by
  apply Classical.byContradiction
  intro w
  apply k
  change real s=scalar 0
  apply eq.mpr;intro e l
  obtain ⟨N,g⟩ := s.cauchy (e/2) (by grind)
  have h : ∃ n,N≤n ∧ Near (s.val n) 0 (e/2) := by
    apply Classical.byContradiction
    intro t
    exact w ⟨e/2,N,by grind,fun n a b => t ⟨n,a,b⟩⟩
  obtain ⟨a,u,v⟩ := h
  refine ⟨N,fun m n i _ => ?_⟩
  have r := (g m a i u).cut v
  rw [show e/2+e/2=e by grind] at r;exact r

theorem gap {a b x y : Rat} (l : 0<a) (k : 0<b)
    (u : ¬Near x 0 a) (v : ¬Near y 0 b) : ¬Near (x*y) 0 (a*b) := by
  have m (z t : Rat) (r : a≤z) (s : b≤t) : a*b≤z*t := by
    have := Rat.mul_le_mul_of_nonneg_right r (show 0≤b by grind)
    have := Rat.mul_le_mul_of_nonneg_left s (show 0≤z by grind)
    grind
  unfold Near at *
  rcases (show a≤x ∨ a≤ -x by grind) with r|r <;>
    rcases (show b≤y ∨ b≤ -y by grind) with s|s <;> have := m _ _ r s <;> grind

instance : Domain Complete where
  inj := fun e => Rat.intCast_inj.mp (scalarInj e)
  prod := by
    intro x y u v t
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨g,rfl⟩ := rep y
    obtain ⟨a,N,l,r⟩ := away u
    obtain ⟨b,M,k,s⟩ := away v
    change real (product f g)=scalar 0 at t
    obtain ⟨P,z⟩ := eq.mp t (a*b) (Rat.mul_pos l k)
    let n := N+M+P
    exact gap l k (r n (by unfold n;omega)) (s n (by unfold n;omega))
      (z n n (by unfold n;omega) (by unfold n;omega))

abbrev Real := Frac Complete
end Arch
end Sel05
