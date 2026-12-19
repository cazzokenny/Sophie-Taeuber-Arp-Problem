import Plus.ConeOpen
open Std Lean.Grind
namespace Orientation.Four
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

structure SplitForm (C : Path4 K → Prop) (Q f g : Path4 K → K) : Prop where
  subspace : ∀ x y, C x → C y → ∀ s t, C (blend x y s t)
  lin : linearTest f
  aux : linearTest g
  prod : ∀ x, C x → 9*Q x=f x*g x

def positivePart (C : Path4 K → Prop) (Q : Path4 K → K) := fun x => C x ∧ 0<Q x

variable {C : Path4 K → Prop} {Q f g : Path4 K → K} {x y : Path4 K}
theorem bothPositive {a b : K} (pa : 0<a) (p : 0<a*b) : 0<b := by
  by_cases h : 0<b
  · exact h
  have := OrderedRing.mul_nonneg (show 0≤a by grind) (show 0≤ -b by grind);grind

theorem SplitForm.convex (sf : SplitForm C Q f g) (hK : completeOrder K) :
    connected (fun z => C z ∧ 0<f z ∧ 0<g z) := by
  apply convexConnected hK
  rintro u v ⟨cu,fu,gu⟩ ⟨cv,fv,gv⟩ t ht jt
  refine ⟨sf.subspace _ _ cu cv _ _,?_,?_⟩
  · unfold segment;rw [sf.lin]
    have add (r s : K) (hr : 0<r) (hs : 0<s) : 0<(1-t)*r+t*s := by
      by_cases hp : 0<t
      · have := OrderedRing.mul_pos hp hs
        have := OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤r by grind);grind
      · have : t=0 := by grind
        rw [this];grind
    exact add _ _ fu fv
  · unfold segment;rw [sf.aux]
    by_cases hp : 0<t
    · have := OrderedRing.mul_pos hp gv
      have := OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤g u by grind);grind
    · have : t=0 := by grind
      rw [this];grind

theorem SplitForm.component (sf : SplitForm C Q f g) (hK : completeOrder K)
    (hx : positivePart C Q x) (hy : positivePart C Q y) (px : 0<f x) :
    inComponent (positivePart C Q) x y ↔ 0<f y := by
  have p (a : Path4 K) (h : positivePart C Q a) : 0<f a*g a := by
    rw [← sf.prod a h.1];exact OrderedRing.mul_pos (by grind) h.2
  constructor
  · intro e
    apply signInvariant sf.lin _ e px
    intro z hz ez
    have t := p _ hz
    rw [ez] at t;grind
  · intro py
    refine ⟨_,?_,sf.convex hK,⟨hx.1,px,bothPositive px (p x hx)⟩,
      ⟨hy.1,py,bothPositive py (p y hy)⟩⟩
    rintro z ⟨cz,fz,gz⟩
    have := sf.prod _ cz
    have := OrderedRing.mul_pos fz gz
    exact ⟨cz,by grind⟩

theorem SplitForm.pair (sf : SplitForm C Q f g) (hK : completeOrder K)
    (hx : positivePart C Q x) (hy : positivePart C Q y) (px : 0<f x) :
    inComponent (positivePart C Q) x y ↔ same Q x y := by
  rw [sf.component hK hx hy px]
  have py := sf.prod _ hy.1
  have p1 := hx.2;have p2 := hy.2;have p3 := sf.prod _ hx.1
  rw [← cone (f x) (g x) _ (g y) px (bothPositive px (by grind)) (by grind)]
  have e (s t : K) : 9*Q (blend x y s t) = (s*f x+t*f y)*(s*g x+t*g y) := by
    rw [sf.prod _ (sf.subspace _ _ hx.1 hy.1 s t),sf.lin,sf.aux]
  constructor <;> intro h u v hu hv hvp <;> have := h u v hu hv hvp <;>
    have := e u v <;> grind

#print axioms SplitForm.pair
end Orientation.Four
