import Plus.StepSelDomain
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

structure Ratio (R : Type) [CommRing R] where
  a : R
  b : R
  nz : b≠0

variable {R : Type} [CommRing R] [Domain R]
def same (x y : Ratio R) := x.a*y.b=y.a*x.b

def relation (R : Type) [CommRing R] [Domain R] : Setoid (Ratio R) where
  r := same
  iseqv := by
    refine ⟨fun _ => rfl,fun h => Eq.symm h,?_⟩
    intro x y z f g;unfold same at *
    apply cancel y.nz;grind

def Frac (R : Type) [CommRing R] [Domain R] := Quotient (relation R)

namespace Frac

def frac (a b : R) (h : b≠0) : Frac R := Quotient.mk (relation R) ⟨a,b,h⟩

theorem eq {a b c d : R} {h : b≠0} {k : d≠0} :
    frac a b h=frac c d k ↔ a*d=c*b :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem rep (x : Frac R) : ∃ (a b : R) (h : b≠0), x=frac a b h := by
  refine Quotient.inductionOn x ?_
  exact fun r => ⟨r.a,r.b,r.nz,rfl⟩

instance : IntCast (Frac R) := ⟨fun n => frac (n:R) 1 (oneNZ _)⟩

instance : Neg (Frac R) := ⟨fun x => Quotient.liftOn x
  (fun r => frac (-r.a) r.b r.nz) (by
    intro r s k;apply eq.mpr;change r.a*s.b=s.a*r.b at k;grind)⟩

instance : Add (Frac R) := ⟨fun x y => Quotient.liftOn₂ x y
  (fun r s => frac (r.a*s.b+s.a*r.b) (r.b*s.b) (Domain.prod r.nz s.nz)) (by
    intro r s u v e f
    change r.a*u.b=u.a*r.b at e
    change s.a*v.b=v.a*s.b at f
    apply eq.mpr;grind)⟩

instance : Mul (Frac R) := ⟨fun x y => Quotient.liftOn₂ x y
  (fun r s => frac (r.a*s.a) (r.b*s.b) (Domain.prod r.nz s.nz)) (by
    intro r s u v e f
    change r.a*u.b=u.a*r.b at e
    change s.a*v.b=v.a*s.b at f
    apply eq.mpr;grind)⟩

theorem cast (n : Int) : (n:Frac R)=frac (n:R) 1 (oneNZ _) := rfl
theorem neg (a b : R) (h : b≠0) : -frac a b h=frac (-a) b h := rfl
theorem add (a b c d : R) (h : b≠0) (k : d≠0) :
    frac a b h+frac c d k=frac (a*d+c*b) (b*d) (Domain.prod h k) := rfl
theorem mul (a b c d : R) (h : b≠0) (k : d≠0) :
    frac a b h*frac c d k=frac (a*c) (b*d) (Domain.prod h k) := rfl
end Frac
end Sel05
