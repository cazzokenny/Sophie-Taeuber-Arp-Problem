import Plus.Ring65Pencil
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {x₀ y₀ z₀ : Int} {Q P : Conic} {M J : Line}

def leading (q : Conic) (l : Line) := q.a*l.b^2-q.b*l.a*l.b+q.c*l.a^2
def slope (q : Conic) (l : Line) :=
  -q.b*l.c*l.b+2*q.c*l.a*l.c+q.d*l.b^2-q.e*l.a*l.b
def offset (q : Conic) (l : Line) :=
  q.c*l.c^2-q.e*l.c*l.b+q.f*l.b^2

theorem plug (q : Conic) (l : Line) (x y z : Int) (h : l.at3 x y z=0) :
    l.b^2*q.at3 x y z =
    leading q l*x^2+(slope q l*x+offset q l*z)*z := by
  have t : y*l.b= -(l.a*x+l.c*z) := by unfold Line.at3 at h;grind
  rw [←scaleConic,t]
  simp only [Conic.at3,leading,slope,offset];grind

theorem lineAfterDrop (h : z₀≠0) (l : M.at3 x₀ y₀ z₀=0)
    (a : Q.at3 x₀ y₀ z₀=0) (p : leading Q M=0) :
    slope Q M*x₀+offset Q M*z₀=0 := by
  have u := plug Q M _ _ _ l
  rw [a,p,Int.mul_zero,Int.zero_mul,Int.zero_add] at u
  exact (Int.mul_eq_zero.mp u.symm).resolve_right h

/-- No division by the second coefficient of M, even at an exceptional height. -/
theorem afterDrop (h : z₀≠0) (l : M.at3 x₀ y₀ z₀=0)
    (a : P.at3 x₀ y₀ z₀=0) (b : Q.at3 x₀ y₀ z₀=0)
    (p : leading P M=0) (q : leading Q M=0) :
    slope P M*offset Q M-offset P M*slope Q M=0 := by
  have t := lineAfterDrop h l a p
  have u := lineAfterDrop h l b q
  apply Int.eq_of_mul_eq_mul_left h
  rw [show z₀*(slope P M*offset Q M-offset P M*slope Q M)=
        slope P M*(slope Q M*x₀+offset Q M*z₀)-slope Q M*(slope P M*x₀+offset P M*z₀)
          by grind,t,u];grind
#print axioms afterDrop

end Ring65
