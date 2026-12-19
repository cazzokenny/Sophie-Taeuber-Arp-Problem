import Plus.StepSelQuad
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R : Type} [Field K] [Domain K] [CommRing R]

def pairing (g : R → R) : List (R × R) → R
  | [] => 0
  | (a,b)::L => a*g b+pairing g L

/-- The inverse image of the identity delta function under the Galois map. -/
def Galois (P Q : Hom R R) :=
  ∃ L,pairing id L=1 ∧ pairing P.f L=0 ∧ pairing Q.f L=0 ∧
    pairing (fun x => P.f (Q.f x)) L=0

structure Torsor (K R : Type) [Field K] [CommRing R] where
  k : Hom K R
  inj : ∀ x y,k.f x=k.f y → x=y
  P : Hom R R
  Q : Hom R R
  pp : ∀ x,P.f (P.f x)=x
  qq : ∀ x,Q.f (Q.f x)=x
  pq : ∀ x,P.f (Q.f x)=Q.f (P.f x)
  pk : ∀ x,P.f (k.f x)=k.f x
  qk : ∀ x,Q.f (k.f x)=k.f x
  fixed : ∀ x,P.f x=x → Q.f x=x → ∃ a,k.f a=x
  delta : Galois P Q

namespace Torsor
variable (A : Torsor K R)
def Eigen (s t v : R) := A.P.f v=s*v ∧ A.Q.f v=t*v

def trace (s t y : R) := y+s*A.P.f y+t*A.Q.f y+(s*t)*A.P.f (A.Q.f y)

omit [Domain K] in
theorem deltaTrace {s t z : R} (h : ∀ y, z*A.trace s t y=0) : z=0 := by
  have g (L : List (R × R)) :
      z*(pairing id L+s*pairing A.P.f L+t*pairing A.Q.f L+
        (s*t)*pairing (fun x => A.P.f (A.Q.f x)) L)=0 := by
    induction L with
    | nil => simp only [pairing];grind
    | cons p L ih =>
      obtain ⟨a,b⟩ := p
      have w := congrArg (fun x => a*x) (h b)
      dsimp only [trace] at w
      simp only [pairing,id_eq];grind
  obtain ⟨L,a,b,c,d⟩ := A.delta
  have w := g L
  rw [a,b,c,d] at w;grind

include A in
theorem nontrivial : (1:R)≠0 := by
  intro e;apply oneNZ K;apply A.inj;rw [A.k.one,A.k.zero,e]

theorem eigenExists (s t : R) (l : s*s=1) (r : t*t=1)
    (ps : A.P.f s=s) (pt : A.P.f t=t) (qs : A.Q.f s=s) (qt : A.Q.f t=t) :
    ∃ x, A.Eigen s t x ∧ UnitV x := by
  have w (y : R) : A.Eigen s t (A.trace s t y) := by
    constructor
    · simp only [trace,A.P.add,A.P.mul,A.pp,ps,pt];grind
    · simp only [trace,A.Q.add,A.Q.mul,←A.pq,A.qq,qs,qt];grind
  have u : ∃ y,A.trace s t y≠0 := by
    apply Classical.byContradiction;intro h
    exact A.nontrivial (A.deltaTrace (s:=s) (t:=t) (fun y => by
      have v : A.trace s t y=0 := Classical.byContradiction fun b => h ⟨y,b⟩
      rw [v];grind))
  obtain ⟨y,v⟩ := u
  let x := A.trace s t y
  have e : A.Eigen s t x := w y
  have pair (z : R) (b : A.Eigen s t z) : ∃ a,A.k.f a=x*z := by
    apply A.fixed
    · rw [A.P.mul,e.1,b.1];grind
    rw [A.Q.mul,e.2,b.2];grind
  obtain ⟨a,ha⟩ := pair x e
  have n : a≠0 := by
    intro h
    rw [h,A.k.zero] at ha
    apply v
    apply A.deltaTrace (s:=s) (t:=t)
    intro b
    obtain ⟨c,d⟩ := pair _ (w b)
    have f : c*c=0 := by
      apply A.inj;rw [A.k.mul,d,A.k.zero];grind
    rw [sqZero f,A.k.zero] at d;exact d.symm
  obtain ⟨b,h⟩ := solveK n 1
  refine ⟨x,e,x*A.k.f b,?_⟩
  have q := congrArg A.k.f h
  rw [A.k.mul,A.k.one,ha] at q;grind

theorem first : ∃ x,A.P.f x= -x ∧ A.Q.f x=x ∧ UnitV x := by
  obtain ⟨x,⟨u,v⟩,l⟩ := A.eigenExists (-1) 1 (by grind) (by grind)
    (by rw [A.P.neg,A.P.one]) A.P.one (by rw [A.Q.neg,A.Q.one]) A.Q.one
  exact ⟨x,by grind,by grind,l⟩
theorem second : ∃ y,A.P.f y=y ∧ A.Q.f y= -y ∧ UnitV y := by
  obtain ⟨y,⟨u,v⟩,l⟩ := A.eigenExists 1 (-1) (by grind) (by grind)
    A.P.one (by rw [A.P.neg,A.P.one]) A.Q.one (by rw [A.Q.neg,A.Q.one])
  exact ⟨y,by grind,by grind,l⟩
end Torsor
end Sel05
