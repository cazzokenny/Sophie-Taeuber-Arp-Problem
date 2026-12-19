import Plus.RootCompact
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Octant
set_option maxHeartbeats 1850000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {L : List I} {s : Vec I K} {F : Vec I K → Vec I K → K}
def scale (a : K) (x : Vec I K) := fun i => a*x i
theorem scaleLinear {f : Vec I K → K} (l : linear f) (t : K) (x : Vec I K) :
    f (scale t x)=t*f x := by
  rw [show scale t x=move (fun _ => 0) x t by funext;dsimp only [scale,move];grind,l,l.zero];grind

theorem eitherWay (lub : completeOrder K) (L : List I) (all : ∀ i,i∈L)
    (hs : signs s) (l : ∀ x,linear (F x)) (m : decreasing (cone s) F) :
    (∃ x,cone s x ∧ ∀ z,cone s z → F z (diff z x)≤0) ∨
    (∃ y,cone s y ∧ pairing L s y=1 ∧ ∀ z,cone s z → 0≤F z y) := by
  obtain ⟨y,h⟩ := feasible lub (coneAt L all hs l) L all L
  have useF (f : Vec I K → K) (p : familyAt L s F f) : f y≤0 :=
    h f p (fun i b => False.elim (b (all i)))
  have r : cone s y := by
    intro i
    have a := useF (fun v => -(s i*v i)) (basicAt
      (by intro u v t;dsimp only [move];grind)
      (by intro x hx;have := hx i;dsimp only [lift];grind))
    grind
  have b := pairLinear L s
  let t := 1-pairing L s y
  have nt : 0≤t := by
    have a := useF (fun x => pairing L s x-1) (basicAt
      (by intro x z u;dsimp only;rw [b,b.zero];grind)
      (by intro x _;dsimp only [lift];rw [b.zero];grind))
    unfold t;grind
  have w (z : Vec I K) (hz : cone s z) : t*F z z≤F z y := by
    have k := l z
    let f := fun x => (1-pairing L s x)*F z z-F z x
    have u : affine f := by
      intro x v c;unfold f;rw [b,k,b.zero,k.zero];grind
    have a := useF f ⟨u,liftAffine L s u,z,hz,1,by grind,by
      intro x hx
      have p := m x z hx hz
      rw [k.subtract] at p;unfold lift f;rw [b.zero,k.zero];grind⟩
    unfold f at a;unfold t;grind
  by_cases q : t=0
  · exact .inr ⟨y,r,by unfold t at q;grind,fun z u => by have := w _ u;rw [q] at this;grind⟩
  refine .inl ⟨scale t⁻¹ y,?_,?_⟩
  · intro i
    have p := r i
    have a : t*(s i*scale t⁻¹ y i)=s i*y i := by
      unfold scale;rw [show t*(s i*(t⁻¹*y i))=t*t⁻¹*(s i*y i) by grind,Field.mul_inv_cancel q];grind
    by_cases e : 0≤s i*scale t⁻¹ y i
    · exact e
    have := OrderedRing.mul_lt_mul_of_pos_left (show s i*scale t⁻¹ y i<0 by grind)
      (show 0<t by grind);grind
  intro z hz
  rw [(l z).subtract,scaleLinear (l z)]
  have a := w z hz
  by_cases j : F z z-t⁻¹*F z y≤0
  · exact j
  have r := OrderedRing.mul_lt_mul_of_pos_left (show 0<F z z-t⁻¹*F z y by grind) (show 0<t by grind)
  rw [show t*(F z z-t⁻¹*F z y)=t*F z z-t*t⁻¹*F z y by grind,Field.mul_inv_cancel q] at r
  grind
#print axioms eitherWay
end Octant
