import Plus.StepSelRestriction
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


open Gaps05
variable {p : Nat} {i j d e f : Int} {K : Type} [Field K] [Domain K]

def scale (p : Nat) : Int := 6*p

theorem scalePos (k : Parameters p i j) : 0<scale p := by
  have := k.large;unfold scale;omega

theorem scaleFree (k : Parameters p i j) : Free (scale p) :=
  freeEntry (a:=6) k (by decide) 0 0

theorem freeNZ (h : Free d) : d≠0 :=
  fun e => h 2 Local05.two (e.symm ▸ Int.dvd_zero _)

theorem scaleNZ (k : Parameters p i j) : scale p≠0 := freeNZ (scaleFree k)

def elliptic (K : Type) [Field K] [Domain K] (k : Parameters p i j) : Curve K where
  A := (scale p:K)*(i:K)
  B := (scale p:K)*((i+j:Int):K)
  smooth := by
    have a := k.il;have b := k.jl
    have t := castNZ K (scaleNZ k)
    have m := castNZ K (by omega : i≠0)
    have n := castNZ K (by omega : i+j≠0)
    have l := castNZ K (by omega : j≠0)
    refine ⟨solveK (Domain.prod t m) 1,solveK (Domain.prod t n) 1,?_⟩
    rw [show (scale p:K)*((i+j:Int):K)-(scale p:K)*i=(scale p:K)*j by grind]
    exact solveK (Domain.prod t l) 1

theorem original (k : Parameters p i j) :
    (elliptic Rat k).A=Curve05.left p i ∧ (elliptic Rat k).B=Curve05.right p i j := by
  unfold elliptic scale Curve05.left Curve05.right
  simp only [Rat.intCast_mul,Rat.intCast_natCast];grind

def names (K : Type) [Field K] [Domain K] (k : Parameters p i j) (a : Free d) (b : Free e) :
    Pair K := ⟨(scale p:K)*d,(scale p:K)*e,
    Domain.prod (castNZ K (scaleNZ k)) (castNZ K (freeNZ a)),
    Domain.prod (castNZ K (scaleNZ k)) (castNZ K (freeNZ b))⟩

theorem restrictNames (K : Type) [Field K] [Domain K] (k : Parameters p i j)
    (a : Free d) (b : Free e) :
    restrict (Scalars.emb K) (cls (names Rat k a b))=cls (names K k a b) := by
  rw [restrictClass,eqClass]
  have t (z : Int) : (Scalars.emb K).f (z:Rat)=(z:K) := Scalars.cast K z
  dsimp only [names,Pair.extend];rw [Hom.mul,Hom.mul,t,t,t]
  exact ⟨Same.refl _,Same.refl _⟩

/-- Local Kummer image after scalar extension of a rational torsor. -/
def LocalAt (K : Type) [Field K] [Domain K] (p : Nat) (i j : Int) (u : H1 Rat) :=
  ∃ E : Curve K,E.A=(scale p:K)*i ∧ E.B=(scale p:K)*((i+j:Int):K) ∧
    InImage E (restrict (Scalars.emb K) u)

def Everywhere (p : Nat) (i j : Int) (u : H1 Rat) :=
  LocalAt Arch.Real p i j u ∧
    ∀ q : Nat,∀ h : IsPrime q,letI : Place q := ⟨h⟩;LocalAt (Qp q) p i j u

def Selmer (p : Nat) (i j : Int) := { u : H1 Rat // Everywhere p i j u }

theorem placeIff (k : Parameters p i j) (u : H1 Rat) : LocalAt K p i j u ↔
    InImage (elliptic K k) (restrict (Scalars.emb K) u) := by
  constructor
  · rintro ⟨⟨A,B,t⟩,rfl,rfl,g⟩
    exact g
  exact fun g => ⟨_,rfl,rfl,g⟩
end Sel05
