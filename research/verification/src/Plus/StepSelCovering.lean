import Plus.StepSelPlaces
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


open Gaps05
variable {p : Nat} {i j d e f : Int} {K : Type} [Field K] [Domain K]

def Condition (p : Nat) (d e f : Int) := ∃ b : Int,0<b ∧ d*e*f=scale p*b^2

theorem Condition.positive (k : Parameters p i j) (g : Condition p d e f) : 0<d*e*f := by
  obtain ⟨b,u,h⟩ := g;rw [h]
  exact Int.mul_pos (scalePos k) (by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos u u)

theorem Condition.third (K : Type) [Field K] [Domain K] (k : Parameters p i j)
    (a : Free d) (b : Free e) (c : Free f) (g : Condition p d e f) :
    Same ((names K k a b).a*(names K k a b).b) ((scale p:K)*f) := by
  obtain ⟨s,_,h⟩ := g
  have t := congrArg (fun n : Int => (n:K)) h
  dsimp only at t
  apply squareProd (v:=(scale p:K)*scale p*s) (names K k a b).left (names K k a b).right
    (Domain.prod (castNZ K (scaleNZ k)) (castNZ K (freeNZ c)))
  dsimp only [names];grind

theorem bothIff (k : Parameters p i j) (a : Free d) (b : Free e) (w : Four K) :
    Both (names K k a b).a (names K k a b).b ((scale p:K)*f)
      (elliptic K k).A (elliptic K k).B w ↔ Fits d e f i j w := by
  have l := castNZ K (scaleNZ k)
  dsimp only [Both,Fits,elliptic,names]
  constructor
  · intro g;exact ⟨cancel l (by grind),cancel l (by grind)⟩
  intro g;grind

theorem fullLocal (K : Type) [Field K] [Domain K] (k : Parameters p i j) (a : Free d)
    (b : Free e) (c : Free f) (g : Condition p d e f) :
    LocalAt K p i j (cls (names Rat k a b)) ↔ HasPoint K d e f i j := by
  rw [placeIff k,restrictNames,imageIff
    (Domain.prod (castNZ K (scaleNZ k)) (castNZ K (freeNZ c))) (g.third K k a b c)]
  simp only [HasPoint,bothIff]

theorem comparison (k : Parameters p i j) (a : Free d) (b : Free e) (c : Free f)
    (g : Condition p d e f) : Everywhere p i j (cls (names Rat k a b)) ↔ Soluble p i j d e f := by
  have l := k.il;have t := k.jl
  have v := (fullLocal Arch.Real k a b c g).trans
    (Arch.realIff (by omega : 0<i) (by omega : 0<j) (g.positive k))
  rw [solubleIff k]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨a,b,c,(v.mp u).1,(v.mp u).2,g,fun q w => ?_⟩
    letI : Place q := ⟨w⟩
    exact (localPoint q).mp ((fullLocal (Qp q) k a b c g).mp (h q w))
  rintro ⟨_,_,_,u,h,_,s⟩
  refine ⟨v.mpr ⟨u,h⟩,fun q w => ?_⟩
  letI : Place q := ⟨w⟩
  exact (fullLocal (Qp q) k a b c g).mpr ((localPoint q).mpr (s q w))
#print axioms comparison
end Sel05
