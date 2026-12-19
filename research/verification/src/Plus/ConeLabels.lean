import Plus.ConeComponents
open Std Lean.Grind
namespace Orientation.Four
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {C : Path4 K → Prop} {Q f g : Path4 K → K} {x y : Path4 K}
def reversePath (v : Path4 K) := blend v v (-1) 0
def exactlyTwo (S : Path4 K → Prop) (u : Path4 K) :=
  S u ∧ S (reversePath u) ∧ ¬inComponent S u (reversePath u) ∧
  ∀ v, S v → (inComponent S u v ↔ ¬inComponent S (reversePath u) v)
theorem SplitForm.two (sf : SplitForm C Q f g) (hK : completeOrder K)
    (hx : positivePart C Q x) (px : 0<f x) :
    exactlyTwo (positivePart C Q) x := by
  have sn : SplitForm C Q (fun z => -f z) (fun z => -g z) := by
    refine ⟨sf.subspace,?_,?_,?_⟩
    · intro u v s t;dsimp only;rw [sf.lin];grind
    · intro u v s t;dsimp only;rw [sf.aux];grind
    · intro u hu;dsimp only;rw [sf.prod _ hu];grind
  have rx : f (reversePath x)= -f x := by unfold reversePath;rw [sf.lin];grind
  have ry : g (reversePath x)= -g x := by unfold reversePath;rw [sf.aux];grind
  have r : positivePart C Q (reversePath x) := by
    have l : C (reversePath x) := sf.subspace x x hx.1 hx.1 _ _
    have a := sf.prod _ l
    rw [rx,ry] at a
    have b := sf.prod _ hx.1;have := hx.2
    exact ⟨l,by grind⟩
  refine ⟨hx,r,?_,?_⟩
  · rw [sf.component hK hx r px];grind
  · intro v hv
    rw [sf.component hK hx hv px,sn.component hK r hv (show 0< -f (reversePath x) by grind)]
    have nv : f v≠0 := by
      intro e
      have s := sf.prod _ hv.1
      rw [e] at s;have := hv.2;grind
    grind

def assigned (C : Path4 K → Prop) (Q : Path4 K → K) (u v : Path4 K) (s : Bool) :=
  positivePart C Q v ∧ (s=true ↔ inComponent (positivePart C Q) u v)
theorem SplitForm.translate (sf : SplitForm C Q f g) (hK : completeOrder K)
    (hx : positivePart C Q x) (px : 0<f x) {s : Bool} (p : assigned C Q x y s) :
    prescribed Q x y s :=
  ⟨p.1.2,p.2.trans (sf.pair hK hx p.1 px)⟩

def f0 (u : Path4 K) := 2*u.b-u.a
def f1 (u : Path4 K) := u.b-2*u.a
def f2 (u : Path4 K) := u.a+u.b
def g0 (u : Path4 K) := 5*u.a+2*u.b
def g1 (u : Path4 K) := 10*u.a+u.b
def g2 (u : Path4 K) := 2*(2*u.b-u.a)
def cl3 (u : Path4 K) := 2*u.a-u.b-u.t=0 ∧ -u.a+5*u.b-4*u.t=0 ∧ u.d=0
def Q3 (u : Path4 K) := 9*u.a*u.b
def f3 (u : Path4 K) := u.a
def g3 (u : Path4 K) := 81*u.b
def U3 : Path4 K := ⟨1,1,1,0⟩

theorem form0 : SplitForm (K:=K) cl0 Q0 f0 g0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v h g s t;simp only [cl0,blend] at *;grind
  · intro u v s t;simp only [f0,blend];grind
  · intro u v s t;simp only [g0,blend];grind
  · intro u hu;simp only [cl0,Q0,f0,g0,wedge] at *;grind
theorem ref0 : positivePart cl0 Q0 (U0 : Path4 K) := by
  simp only [positivePart,cl0,Q0,U0,wedge];grind

theorem form1 : SplitForm (K:=K) cl1 Q1 f1 g1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v h g s t;simp only [cl1,blend] at *;grind
  · intro u v s t;simp only [f1,blend];grind
  · intro u v s t;simp only [g1,blend];grind
  · intro u hu;simp only [cl1,Q1,f1,g1,wedge] at *;grind
theorem ref1 : positivePart cl1 Q1 (U1 : Path4 K) := by
  simp only [positivePart,cl1,Q1,U1,wedge];grind

theorem form2 : SplitForm (K:=K) cl2 Q2 f2 g2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v h g s t;simp only [cl2,blend] at *;grind
  · intro u v s t;simp only [f2,blend];grind
  · intro u v s t;simp only [g2,blend];grind
  · intro u hu;simp only [cl2,Q2,f2,g2,wedge] at *;grind
theorem ref2 : positivePart cl2 Q2 (U2 : Path4 K) := by
  simp only [positivePart,cl2,Q2,U2,wedge];grind

theorem form3 : SplitForm (K:=K) cl3 Q3 f3 g3 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v h g s t;simp only [cl3,blend] at *;grind
  · intro u v s t;simp only [f3,blend]
  · intro u v s t;simp only [g3,blend];grind
  · intro u hu;simp only [cl3,Q3,f3,g3] at *;grind
theorem ref3 : positivePart cl3 Q3 (U3 : Path4 K) := by
  simp only [positivePart,cl3,Q3,U3];grind
theorem labelsAreComponents (hK : completeOrder K) :
    exactlyTwo (positivePart cl0 Q0) (U0 : Path4 K) ∧
    exactlyTwo (positivePart cl1 Q1) (U1 : Path4 K) ∧
    exactlyTwo (positivePart cl2 Q2) (U2 : Path4 K) ∧
    exactlyTwo (positivePart cl3 Q3) (U3 : Path4 K) := by
  exact ⟨form0.two hK ref0 (by unfold f0 U0;grind),
    form1.two hK ref1 (by unfold f1 U1;grind),
    form2.two hK ref2 (by unfold f2 U2;grind),
    form3.two hK ref3 (by unfold f3 U3;grind)⟩
#print axioms labelsAreComponents
end Orientation.Four
