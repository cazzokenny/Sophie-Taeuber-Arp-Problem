import Plus.Ring65Weights
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem noSquareFee {w : Nat} {a x : Int} (u : Narrow04.Index k)
    (p : 0<s) (h : Fee s k w a) (e : a=x^2) : False := by
  obtain ⟨b,c,r⟩ := h
  rw [e] at r
  rcases u with rfl|j
  · exact Ten04.noSquareMass p b c r
  have big : 11≤k := by omega
  have hp : IsPrime k := by rcases j with rfl|rfl|rfl;exact p11;exact p13;exact p17
  by_cases t : x=0
  · have l := Int.mul_pos (show 0<(6:Int)*w by omega) (Int.mul_pos p p)
    rw [show s*s=s^2 by grind] at l
    rw [t] at r;grind
  by_cases q : 0<x
  · exact Arm05.noTriangleMass hp big q p b c r
  exact Arm05.noTriangleMass (t:=-x) hp big (by omega) p b c (by grind)

variable {r₀ a₀ b₀ c₀ d₀ x₀ : Int}

theorem squareBottom (u : Narrow04.Index k) (p : 0<s)
    (f : Balance s k r₀ a₀ b₀ c₀ d₀) (e : a₀=x₀^2) : False := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := f;exact noSquareFee u p h e

theorem squareRight (u : Narrow04.Index k) (p : 0<s)
    (f : Balance s k r₀ a₀ b₀ c₀ d₀) (e : b₀=x₀^2) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := f;exact noSquareFee u p h e

theorem squareTop (u : Narrow04.Index k) (p : 0<s)
    (f : Balance s k r₀ a₀ b₀ c₀ d₀) (e : c₀=x₀^2) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := f;exact noSquareFee u p h e
#print axioms noSquareFee

end Ring65
