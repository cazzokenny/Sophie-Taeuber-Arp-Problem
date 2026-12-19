import Plus.StepSelNormalize
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


open Gaps05
variable {p : Nat} {i j d e f : Int}

theorem pairEntry (k : Parameters p i j) {x : Rat} (t : x≠0) :
    ∃ d : Int,Free d ∧ Same ((scale p:Rat)*d) x := by
  have n := castNZ Rat (scaleNZ k)
  obtain ⟨d,a,u⟩ := normalize (Domain.prod n t)
  have r := (Same.refl (scale p:Rat)).mul u.rev
  rw [show (scale p:Rat)*(scale p*x)=(scale p:Rat)*scale p*x by grind] at r
  have m := (Same.double n).mul (Same.refl x)
  rw [show 1*x=x by grind] at m
  exact ⟨d,a,r.chain m⟩

theorem thirdEntry (k : Parameters p i j) (a : Free d) (b : Free e) :
    ∃ f : Int,Free f ∧ Condition p d e f := by
  have n := castNZ Rat (scaleNZ k)
  have t := Int.mul_ne_zero (freeNZ a) (freeNZ b)
  have u := castNZ Rat t
  obtain ⟨f,c,h⟩ := normalize (Domain.prod n u)
  have r := (h.turn u).rev
  rw [←Rat.intCast_mul] at r
  exact ⟨f,c,integralFactor (scaleFree k) (Int.mul_ne_zero t (freeNZ c)) r⟩

theorem represent (k : Parameters p i j) (u : H1 Rat) :
    ∃ d e f,∃ a : Free d,∃ b : Free e,Free f ∧ Condition p d e f ∧ cls (names Rat k a b)=u := by
  induction u using Quotient.ind with
  | _ D =>
    obtain ⟨d,a,v⟩ := pairEntry k D.left
    obtain ⟨e,b,w⟩ := pairEntry k D.right
    obtain ⟨f,c,h⟩ := thirdEntry k a b
    exact ⟨d,e,f,a,b,c,h,eqClass.mpr ⟨v,w⟩⟩

theorem distinct {x y z : Int} (k : Parameters p i j)
    (a : Free d) (b : Free e) (c : Free f) (g : Condition p d e f)
    (a' : Free x) (b' : Free y) (c' : Free z) (g' : Condition p x y z)
    (w : cls (names Rat k a b)=cls (names Rat k a' b')) : (d,e,f)=(x,y,z) := by
  have n := castNZ Rat (scaleNZ k)
  obtain ⟨u,v⟩ := eqClass.mp w
  have t := (g.third Rat k a b c).rev.chain ((u.mul v).chain (g'.third Rat k a' b' c'))
  exact Prod.ext (uniqueFree a a' (Same.drop n u))
    (Prod.ext (uniqueFree b b' (Same.drop n v)) (uniqueFree c c' (Same.drop n t)))

theorem unpack (k : Parameters p i j) (h : Soluble p i j d e f) :
    Free d ∧ Free e ∧ Free f ∧ Condition p d e f := by
  obtain ⟨a,b,c,_,_,g,_⟩ := (solubleIff k).mp h
  exact ⟨a,b,c,g⟩

def toSelmer (k : Parameters p i j) (u : Descent p i j) : Selmer p i j :=
  let v := unpack k u.property
  ⟨cls (names Rat k v.1 v.2.1),(comparison k v.1 v.2.1 v.2.2.1 v.2.2.2).mpr u.property⟩

theorem bijective (p : Nat) : Compare p (Selmer p) := by
  intro i j k
  refine ⟨toSelmer k,?_,?_⟩
  · rintro ⟨⟨d,e,f⟩,h⟩ ⟨⟨x,y,z⟩,l⟩ t
    obtain ⟨a,b,c,g⟩ := unpack k h
    obtain ⟨u,v,w,r⟩ := unpack k l
    exact Subtype.ext (distinct k a b c g u v w r (congrArg Subtype.val t))
  rintro ⟨y,t⟩
  obtain ⟨d,e,f,a,b,c,g,h⟩ := represent k y
  have l := (comparison k a b c g).mp (h.symm ▸ t)
  exact ⟨⟨⟨d,e,f⟩,l⟩,Subtype.ext h⟩
#print axioms bijective
end Sel05
