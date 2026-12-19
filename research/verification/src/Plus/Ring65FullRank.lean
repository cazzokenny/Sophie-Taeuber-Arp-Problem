import Plus.Ring65DropDegree
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {x₀ y₀ z₀ : Int} {Q P : Conic} {M J : Line}

def rel (a b c p q : Line) (g : Int) : Line :=
  ⟨q.a*a.a+(q.b-p.a)*b.a-p.b*c.a+g*q.c,
   q.a*a.b+(q.b-p.a)*b.b-p.b*c.b-g*p.c,
   q.a*a.c+(q.b-p.a)*b.c-p.b*c.c⟩

variable {U V₀ W₀ : Line} {g u₀ : Int}

theorem relation (nz : z₀≠0)
    (a : U.at3 x₀ y₀ z₀*z₀=g*x₀^2) (b : V₀.at3 x₀ y₀ z₀*z₀=g*x₀*y₀)
    (c : W₀.at3 x₀ y₀ z₀*z₀=g*y₀^2)
    (m : M.at3 x₀ y₀ z₀*z₀=g*x₀*u₀) (j : J.at3 x₀ y₀ z₀*z₀=g*y₀*u₀) :
    (rel U V₀ W₀ M J g).at3 x₀ y₀ z₀=0 := by
  apply killSquare nz
  have r : (rel U V₀ W₀ M J g).at3 x₀ y₀ z₀*z₀ =
      J.a*(U.at3 x₀ y₀ z₀*z₀)+(J.b-M.a)*(V₀.at3 x₀ y₀ z₀*z₀)-
      M.b*(W₀.at3 x₀ y₀ z₀*z₀)+g*(J.c*x₀-M.c*y₀)*z₀ := by
    simp only [rel,Line.at3];grind
  rw [a,b,c] at r
  have l : (rel U V₀ W₀ M J g).at3 x₀ y₀ z₀*z₀ =
      g*(x₀*J.at3 x₀ y₀ z₀-y₀*M.at3 x₀ y₀ z₀) := by
    rw [r];unfold Line.at3;grind
  rw [show z₀^2*(rel U V₀ W₀ M J g).at3 x₀ y₀ z₀ =
        ((rel U V₀ W₀ M J g).at3 x₀ y₀ z₀*z₀)*z₀ by grind,l,
      show g*(x₀*J.at3 x₀ y₀ z₀-y₀*M.at3 x₀ y₀ z₀)*z₀ =
        g*(x₀*(J.at3 x₀ y₀ z₀*z₀)-y₀*(M.at3 x₀ y₀ z₀*z₀)) by grind,j,m]
  grind

theorem rankThree (nz : z₀≠0)
    (a : U.at3 x₀ y₀ z₀*z₀=g*x₀^2) (b : V₀.at3 x₀ y₀ z₀*z₀=g*x₀*y₀)
    (c : W₀.at3 x₀ y₀ z₀*z₀=g*y₀^2) (l : Q.at3 x₀ y₀ z₀=0) :
    let r := (rel U V₀ W₀ U V₀ g).cross (rel U V₀ W₀ V₀ W₀ g)
    Q.at3 r.a r.b r.c=0 := by
  have x := relation (M:=U) (J:=V₀) (u₀:=x₀) nz a b c (by rw [a];grind) (by rw [b];grind)
  have y := relation (M:=V₀) (J:=W₀) (u₀:=y₀) nz a b c b (by rw [c];grind)
  exact twoLines nz x y l
#print axioms rankThree

end Ring65
