import Plus.Exceptional
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1200000

/-- Local right slope and signed jump, for rational arguments and
piecewise affine functions with the right-continuous convention. -/
def Jet (x : Rat) (f : Rat → Rat) (s j : Rat) :=
  ∃ d l : Rat, 0<d ∧ ∀ h : Rat, 0<h → h<d →
    f (x+h)=f x+s*h ∧ f (x-h)=f x-j-l*h

variable {x y s t j k : Rat} {f g : Rat → Rat}

theorem Jet.add (a : Jet x f s j) (b : Jet x g t k) :
    Jet x (fun u => f u+g u) (s+t) (j+k) := by
  obtain ⟨d,l,p,w⟩ := a;obtain ⟨e,m,r,v⟩ := b
  refine ⟨min d e,l+m,by grind,?_⟩
  intro h u z
  obtain ⟨l1,l2⟩ := w h u (by grind);obtain ⟨m1,m2⟩ := v h u (by grind)
  dsimp only;rw [l1,l2,m1,m2];grind

theorem Jet.sub (a : Jet x f s j) (b : Jet x g t k) :
    Jet x (fun u => f u-g u) (s-t) (j-k) := by
  obtain ⟨d,l,p,w⟩ := a;obtain ⟨e,m,r,v⟩ := b
  refine ⟨min d e,l-m,by grind,?_⟩
  intro h u z
  obtain ⟨l1,l2⟩ := w h u (by grind);obtain ⟨m1,m2⟩ := v h u (by grind)
  dsimp only;rw [l1,l2,m1,m2];grind

theorem Jet.scale (a : Jet x f s j) (c : Rat) :
    Jet x (fun u => c*f u) (c*s) (c*j) := by
  obtain ⟨d,l,p,w⟩ := a
  refine ⟨d,c*l,p,?_⟩
  intro h u z
  obtain ⟨l1,l2⟩ := w h u z
  dsimp only;rw [l1,l2];grind

theorem Jet.unique (a : Jet x f s j) (b : Jet x g t k) (e : ∀ u,f u=g u) :
    s=t ∧ j=k := by
  obtain ⟨d,l,p,w⟩ := a.sub b
  let h := d/3
  have q : h*3=d := Rat.div_mul_cancel (by grind)
  have u : 0<h := by grind
  obtain ⟨r1,r2⟩ := w h u (by grind)
  obtain ⟨_,r3⟩ := w (2*h) (by grind) (by grind)
  simp only [e] at r1 r2 r3
  exact ⟨canc u (by grind),by grind⟩

theorem Jet.sum {α : Type} (xs : List α) (f : α → Rat → Rat) (u v : α → Rat)
    (a : ∀ i, Jet x (f i) (u i) (v i)) :
    Jet x (fun z => total xs (fun i => f i z)) (total xs u) (total xs v) := by
  induction xs with
  | nil => exact ⟨1,0,by grind,by simp only [nil];intros;grind⟩
  | cons i xs ih => exact (a i).add ih

def step (a u : Rat) : Rat := if a≤u then 1 else 0
def ramp (a u : Rat) := max (u-a) 0

theorem stepJet (x a : Rat) : Jet x (step a) 0 (stamp x a 1) := by
  by_cases p : a<x
  · exact ⟨x-a,0,by grind,by intro h u w;unfold step stamp;grind⟩
  by_cases r : x<a
  · exact ⟨a-x,0,by grind,by intro h u w;unfold step stamp;grind⟩
  exact ⟨1,0,by grind,by intro h u w;unfold step stamp;grind⟩

theorem rampJet (x a : Rat) : Jet x (ramp a) (step a x) 0 := by
  by_cases p : a<x
  · exact ⟨x-a,1,by grind,by intro h u w;unfold ramp step;grind⟩
  by_cases r : x<a
  · exact ⟨a-x,0,by grind,by intro h u w;unfold ramp step;grind⟩
  exact ⟨1,0,by grind,by intro h u w;unfold ramp step;grind⟩
end Thin
