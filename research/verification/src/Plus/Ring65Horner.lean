import Plus.Ring65FullRank
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

/-- The list starts at the constant coefficient, with the leading
coefficient A stored separately. -/
def hom (A x y : Int) : List Int → Int
  | [] => A
  | a::l => x*hom A x y l+a*y^(l.length+1)

def der (A x : Int) : List Int → Int
  | [] => 0
  | _::l => hom A x 1 l+x*der A x l

variable {A x₀ y₀ g : Int} {L₀ : List Int}

theorem denDivide (c : y₀.natAbs.Coprime x₀.natAbs) (w : y₀∣hom A x₀ y₀ L₀) :
    y₀∣A := by
  induction L₀ with
  | nil => exact w
  | cons a l ih =>
    have m : y₀ ∣ a*y₀^(l.length+1) := by
      rw [Int.pow_succ];exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_left _ _)
    have t := Int.dvd_sub w m
    rw [hom,Int.add_sub_cancel] at t
    apply ih
    have b := Int.natAbs_dvd_natAbs.mpr t
    rw [Int.natAbs_mul] at b
    exact Int.natAbs_dvd_natAbs.mp (c.dvd_of_dvd_mul_left b)

theorem homScale (A x y g : Int) (l : List Int) :
    hom A (g*x) (g*y) l=g^l.length*hom A x y l := by
  induction l with
  | nil => simp [hom]
  | cons a l ih =>
    rw [hom,hom,ih,List.length_cons,Int.mul_pow,Int.pow_succ g];grind

/-- Integral Taylor identity with no division by the denominator. -/
theorem firstOrder (A u v x : Int) (l : List Int) :
    ∃r : Int,v*hom A u v l = v^(l.length+1)*hom A x 1 l +
      v^l.length*(u-v*x)*der A x l+(u-v*x)^2*r := by
  induction l with
  | nil => exact ⟨0,by simp [hom,der,Int.pow_one]⟩
  | cons a l ih =>
    obtain ⟨r,t⟩ := ih
    refine ⟨v^l.length*der A x l+u*r,?_⟩
    rw [hom,hom,der,List.length_cons,
      show v*(u*hom A u v l+a*v^(l.length+1))=u*(v*hom A u v l)+a*v*v^(l.length+1) by grind,t]
    simp only [Int.pow_succ,Int.one_pow]
    grind
#print axioms denDivide
#print axioms firstOrder

end Ring65
