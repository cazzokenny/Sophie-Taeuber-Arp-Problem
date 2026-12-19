import Plus.StepSelTorsor
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R : Type} [Field K] [Domain K] [CommRing R]

theorem diagonal (P Q : Hom R R) {x y : R}
    (a : P.f x= -x) (b : P.f y=y) (c : Q.f x=x) (d : Q.f y= -y)
    (u : UnitV x) (v : UnitV y) (w : UnitV (2:R)) : Galois P Q := by
  obtain ⟨r,g⟩ := u
  obtain ⟨s,h⟩ := v
  obtain ⟨t,i⟩ := w
  let m := t*t
  refine ⟨[(m,1),(m*r,x),(m*s,y),(m*r*s,x*y)],?_⟩
  simp only [m,pairing,id_eq,P.one,Q.one,P.mul,Q.mul,P.neg,a,b,c,d]
  constructor
  · grind
  exact ⟨by grind,by grind,by grind⟩

structure Pair (K : Type) [Field K] where
  a : K
  b : K
  left : a≠0
  right : b≠0

namespace Pair
open Quad
variable (D : Pair K)
abbrev A := Quad D.a
abbrev B := Quad ((base D.a).f D.b)
def k : Hom K D.B := (base _).after (base D.a)
def X : D.B := (base _).f (gen D.a)
def Y : D.B := gen _
def P : Hom D.B D.B where
  f v := ⟨(bar D.a).f v.x,(bar D.a).f v.y⟩
  add := by intro x y;apply ext <;> simp only [ax,ay,Hom.add]
  mul := by
    have h : (bar D.a).f ((base D.a).f D.b)=(base D.a).f D.b := by
      apply ext;· rfl
      change -(0:K)=0;grind
    intro x y
    apply ext <;> simp only [mx,my,Hom.mul,Hom.add,h]
  one := by
    rw [←D.k.one]
    apply ext
    · change (bar D.a).f ((base _).f 1)=(base _).f 1
      rw [Hom.one,Hom.one]
    exact (bar D.a).zero

def Q : Hom D.B D.B := bar _

omit [Domain K] in
theorem facts : D.P.f D.X= -D.X ∧ D.P.f D.Y=D.Y ∧ D.Q.f D.X=D.X ∧ D.Q.f D.Y= -D.Y := by
  have b : (bar D.a).f (gen D.a)= -gen D.a := by
    apply ext <;> simp only [bar,gen,ny,nx] <;> grind
  refine ⟨?_,?_,?_,?_⟩
  · apply ext
    · exact b
    change (bar D.a).f 0= -0
    rw [Hom.zero];grind
  · apply ext
    · exact (bar D.a).zero
    exact (bar D.a).one
  · apply ext
    · rfl
    change -(0:D.A)=0;grind
  apply ext
  · change (0:D.A)= -0;grind
  rfl

omit [Domain K] in
theorem XX : D.X*D.X=D.k.f D.a := by
  unfold X;rw [←Hom.mul,square];rfl

omit [Domain K] in
theorem YY : D.Y*D.Y=D.k.f D.b := square _

omit [Domain K] in
theorem scalarInj (x y : K) (e : D.k.f x=D.k.f y) : x=y :=
  congrArg (fun t : D.B => t.x.x) e

omit [Domain K] in
theorem pk (z : K) : D.P.f (D.k.f z)=D.k.f z := by
  apply ext
  · apply ext;· rfl
    change -(0:K)=0;grind
  exact (bar D.a).zero

omit [Domain K] in
theorem qk (z : K) : D.Q.f (D.k.f z)=D.k.f z := by
  apply ext
  · rfl
  change -(0:D.A)=0;grind

theorem fixed (v : D.B) (p : D.P.f v=v) (q : D.Q.f v=v) : ∃ z,D.k.f z=v := by
  refine ⟨v.x.x,?_⟩
  apply ext
  · apply ext
    · rfl
    have l : -v.x.y=v.x.y := congrArg (fun t : D.B => t.x.y) p
    exact (opposite l.symm).symm
  have h : -v.y=v.y := congrArg Quad.y q
  exact (UnitV.twice (twoUnit (base D.a)) (x:=v.y) (by grind)).symm

omit [Domain K] in
theorem rootUnit {d : K} {x : D.B} (l : d≠0) (g : x*x=D.k.f d) : UnitV x := by
  obtain ⟨y,w⟩ := D.k.unit (x:=d) (solveK l 1)
  exact ⟨x*y,by rw [←g] at w;grind⟩

def model : Torsor K D.B where
  k := D.k
  inj := D.scalarInj
  P := D.P
  Q := D.Q
  pp := by
    intro x;apply ext <;> apply ext <;> simp only [P,bar] <;> grind
  qq := by
    intro x;apply ext <;> simp only [Q,bar] <;> grind
  pq := by
    intro x;apply ext;· rfl
    exact (bar D.a).neg _
  pk := D.pk
  qk := D.qk
  fixed := D.fixed
  delta := diagonal _ _ D.facts.1 D.facts.2.1 D.facts.2.2.1 D.facts.2.2.2
    (D.rootUnit D.left D.XX) (D.rootUnit D.right D.YY) (twoUnit D.k)
end Pair
end Sel05
