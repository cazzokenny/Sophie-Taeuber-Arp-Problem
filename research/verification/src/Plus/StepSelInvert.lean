import Plus.StepSelHalf
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {R : Type} [CommRing R] {A B X Y : R}

namespace Half
variable (h : Half A B X Y)

theorem ext {x y : Half A B X Y} (l : x.U=y.U) (k : x.V=y.V) (t : x.m=y.m) : x=y := by
  cases x;cases y;congr

theorem slopes : ∃ a b c : R,h.U*a=h.V ∧ (h.U+A)*b=h.V ∧ (h.U+B)*c=h.V ∧
    b*c=h.U ∧ a*c=h.U+A ∧ a*b=h.U+B ∧ a+b+c=2*h.m := by
  have e := h.live.mul h.live
  have f := h.curve
  unfold On at f
  rw [f] at e
  have i := e.left.left
  have j := e.left.right
  have k := e.right
  obtain ⟨a,u⟩ := i.solve h.V
  obtain ⟨b,v⟩ := j.solve h.V
  obtain ⟨c,w⟩ := k.solve h.V
  have g : h.V*a=(h.U+A)*(h.U+B) := i.cancel (by
    calc
      _ = h.V*(h.U*a) := by grind
      _ = _ := by rw [u,f];grind)
  have l : h.V*b=h.U*(h.U+B) := j.cancel (by
    calc
      _ = h.V*((h.U+A)*b) := by grind
      _ = _ := by rw [v,f];grind)
  have n : h.V*c=h.U*(h.U+A) := k.cancel (by
    calc
      _ = h.V*((h.U+B)*c) := by grind
      _ = _ := by rw [w,f];grind)
  refine ⟨a,b,c,u,v,w,h.live.cancel ?_,h.live.cancel ?_,h.live.cancel ?_,h.live.cancel ?_⟩
  · calc
      _ = (h.V*b)*c := by grind
      _ = _ := by rw [l];grind
  · calc
      _ = (h.V*a)*c := by grind
      _ = _ := by rw [g];grind
  · calc
      _ = (h.V*a)*b := by grind
      _ = _ := by rw [g];grind
  have := h.tangent;grind

theorem recover (s : Smooth A B) : ∃ w : Roots A B X Y,w.half s=h := by
  obtain ⟨a,b,c,va,vb,vc,u,v,w,t⟩ := h.slopes
  let r := h.m-a
  let l := h.m-b
  let n := h.m-c
  have e : r*r=X := by have := h.horiz;unfold r;grind
  have f : l*l=X+A := by have := h.horiz;unfold l;grind
  have g : n*n=X+B := by have := h.horiz;unfold n;grind
  have i : r+l=c := by unfold r l;grind
  have j : r+n=b := by unfold r n;grind
  have k : l+n=a := by unfold l n;grind
  have m : r+l+n=h.m := by unfold r l n;grind
  have p : (r+l)*(r+n)=h.U := by rw [i,j];grind
  have q : (r+l)*(r+n)*(l+n)=h.V := by rw [p,k,va]
  have d : r*l*n=Y := by
    calc
      _ = (r+l+n)*((r+l)*(r+n)-r*r)-(r+l)*(r+n)*(l+n) := by grind
      _ = _ := by rw [m,q,p,e,h.vert]
  exact ⟨⟨r,l,n,e,f,g,d⟩,ext p q m⟩
#print axioms recover
end Half
end Sel05
