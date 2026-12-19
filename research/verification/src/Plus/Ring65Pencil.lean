import Plus.Ring65Conic
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {x₀ y₀ z₀ : Int} {Q P : Conic} {M J : Line}

theorem squareBorder (l : M.at3 x₀ y₀ z₀=0) (a : Q.at3 x₀ y₀ z₀=0) :
    z₀^2*border Q M = -(polar Q x₀ y₀ z₀ M.b (-M.a) 0)^2 := by
  have h := bordered Q ⟨x₀,y₀,z₀⟩ ⟨M.b,-M.a,0⟩
  have e : Line.cross ⟨x₀,y₀,z₀⟩ ⟨M.b,-M.a,0⟩=⟨M.a*z₀,M.b*z₀,M.c*z₀⟩ := by
    simp only [Line.mk.injEq,Line.cross,Line.at3] at *;grind
  have u : border Q ⟨M.a*z₀,M.b*z₀,M.c*z₀⟩=z₀^2*border Q M := by
    simp only [border];grind
  rw [e,u] at h
  simpa only [a,Int.mul_zero,Int.zero_mul,Int.zero_sub] using h

def discriminant (p q : Conic) (l : Line) :=
  (border (conicSum p q) l-border p l-border q l)^2-4*border p l*border q l

theorem pencil (h : z₀≠0) (l : M.at3 x₀ y₀ z₀=0)
    (a : P.at3 x₀ y₀ z₀=0) (b : Q.at3 x₀ y₀ z₀=0) :
    discriminant P Q M=0 := by
  have c : (conicSum P Q).at3 x₀ y₀ z₀=0 := by
    rw [show (conicSum P Q).at3 x₀ y₀ z₀=P.at3 x₀ y₀ z₀+Q.at3 x₀ y₀ z₀ by
      simp only [Conic.at3,conicSum];grind,a,b];rfl
  have d := squareBorder l c
  rw [show polar (conicSum P Q) x₀ y₀ z₀ M.b (-M.a) 0 =
      polar P x₀ y₀ z₀ M.b (-M.a) 0 + polar Q x₀ y₀ z₀ M.b (-M.a) 0 by
        simp only [polar,conicSum];grind] at d
  have key (t x y z : Int) :
      t^2*((z-x-y)^2-4*x*y)=(t*z-t*x-t*y)^2-4*(t*x)*(t*y) := by grind
  have nz : z₀^2≠0 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_ne_zero h h
  apply killSquare nz
  rw [discriminant,key,d,squareBorder l a,squareBorder l b];grind
#print axioms pencil

end Ring65
