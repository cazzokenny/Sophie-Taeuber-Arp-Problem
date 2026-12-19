import Plus.Ring65Height
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

/-- Coefficients use the order XX, XY, YY, XZ, YZ, ZZ. -/
structure Conic where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
structure Line where
  a : Int
  b : Int
  c : Int

def Line.at3 (l : Line) (x y z : Int) := l.a*x+l.b*y+l.c*z
def Conic.at3 (q : Conic) (x y z : Int) :=
  q.a*x^2+q.b*x*y+q.c*y^2+(q.d*x+q.e*y+q.f*z)*z

def Line.cross (l m : Line) : Line :=
  ⟨l.b*m.c-l.c*m.b,l.c*m.a-l.a*m.c,l.a*m.b-l.b*m.a⟩
def conicSum (p q : Conic) : Conic :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f⟩
def polar (q : Conic) (a b c i j k : Int) :=
  2*q.a*a*i+q.b*(a*j+b*i)+2*q.c*b*j+q.d*(a*k+c*i)+q.e*(b*k+c*j)+2*q.f*c*k

def border (q : Conic) (l : Line) :=
  (4*q.c*q.f-q.e^2)*l.a^2 + 2*(q.d*q.e-2*q.b*q.f)*l.a*l.b +
  (4*q.a*q.f-q.d^2)*l.b^2 + 2*(q.b*q.e-2*q.c*q.d)*l.a*l.c +
  2*(q.b*q.d-2*q.a*q.e)*l.b*l.c + (4*q.a*q.c-q.b^2)*l.c^2

variable {x₀ y₀ z₀ : Int} {Q P : Conic} {M J : Line}
theorem bordered (q : Conic) (l m : Line) :
    border q (l.cross m) =
      4*q.at3 l.a l.b l.c*q.at3 m.a m.b m.c - (polar q l.a l.b l.c m.a m.b m.c)^2 := by
  unfold border Line.cross Conic.at3 polar;dsimp;grind

theorem Line.intersection (l : M.at3 x₀ y₀ z₀=0) (m : J.at3 x₀ y₀ z₀=0) :
    (M.cross J).a*z₀=(M.cross J).c*x₀ ∧
    (M.cross J).b*z₀=(M.cross J).c*y₀ := by
  simp only [Line.at3,Line.cross] at *
  constructor
  · calc
      _ = M.b*(J.a*x₀+J.b*y₀+J.c*z₀)-J.b*(M.a*x₀+M.b*y₀+M.c*z₀)+
            (M.a*J.b-M.b*J.a)*x₀ := by grind
      _ = _ := by rw [l,m];grind
  calc
    _ = J.a*(M.a*x₀+M.b*y₀+M.c*z₀)-M.a*(J.a*x₀+J.b*y₀+J.c*z₀)+
          (M.a*J.b-M.b*J.a)*y₀ := by grind
    _ = _ := by rw [l,m];grind

theorem scaleConic (q : Conic) (g x y z : Int) :
    q.at3 (x*g) (y*g) (z*g)=g^2*q.at3 x y z := by unfold Conic.at3;grind
theorem killSquare {x y : Int} (a : x≠0) (b : x^2*y=0) : y=0 := by
  exact (Int.mul_eq_zero.mp b).resolve_left (by
    rw [Int.pow_succ,Int.pow_one];exact Int.mul_ne_zero a a)

/-- Project two linear constraints and a quadratic, allowing coincident lines. -/
theorem twoLines (h : z₀≠0) (l : M.at3 x₀ y₀ z₀=0) (m : J.at3 x₀ y₀ z₀=0)
    (a : Q.at3 x₀ y₀ z₀=0) :
    Q.at3 (M.cross J).a (M.cross J).b (M.cross J).c=0 := by
  obtain ⟨u,v⟩ := Line.intersection l m
  apply killSquare h
  rw [←scaleConic,u,v,Int.mul_comm _ z₀,Int.mul_comm _ x₀,Int.mul_comm _ y₀,scaleConic,a,Int.mul_zero]
#print axioms bordered
#print axioms twoLines

end Ring65
