import Plus.StepSupport
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1900000
variable {A B k U V X Z T : Int}

def Prim (Z T : Int) := ∀ q : Nat, IsPrime q → 3<q → (q:Int)∣Z → (q:Int)∣T → False

structure Conic (A B k U V X Z T : Int) : Prop where
  left : 0<A
  right : 0<B
  level : 0<k
  point : 0<V
  smoothA : Smooth A
  smoothB : Smooth B
  smoothK : Smooth k
  base : B*V^2-A*U^2=47*k
  test : B*Z^2-A*X^2=47*k*T^2
  pos : 0<Z
  unit : ¬47∣2*B*V*Z
  prim : Prim Z T

def L (A B k U V X Z T : Int) := B*V*Z+A*U*X+47*k*T

theorem Conic.align (e : Conic A B k U V X Z T) :
    ∃ Y : Int, Y^2=X^2 ∧ 47∣B*V*Z-A*U*Y := by
  have h := e.base;have g := e.test
  have eq : (B*V*Z)^2-(A*U*X)^2=47*(k*B*Z^2+A*U^2*k*T^2) := by
    rw [show (B*V*Z)^2-(A*U*X)^2=(B*V^2-A*U^2)*(B*Z^2)+A*U^2*(B*Z^2-A*X^2) by grind,h,g]
    grind
  have d : (↑(47:Nat):Int)∣(B*V*Z-A*U*X)*(B*V*Z+A*U*X) := ⟨k*B*Z^2+A*U^2*k*T^2,by grind⟩
  by_cases m : (↑(47:Nat):Int)∣B*V*Z-A*U*X
  · exact ⟨X,rfl,m⟩
  exact ⟨-X,by grind,Zig.viaD (Zig.remove prime47 m d) (by grind)⟩

theorem Conic.change {Y t : Int} (e : Conic A B k U V X Z T)
    (x : Y^2=X^2) (t1 : t=T ∨ t= -T) : Conic A B k U V Y Z t := by
  have h : t^2=T^2 := by rcases t1 with l|l <;> rw [l] <;> grind
  refine ⟨e.left,e.right,e.level,e.point,e.smoothA,e.smoothB,e.smoothK,e.base,
    by rw [x,h,e.test],e.pos,e.unit,?_⟩
  intro q hp u z w
  apply e.prim q hp u z
  rcases t1 with rfl|rfl
  · exact w
  exact Int.dvd_neg.mp w

theorem Conic.product (e : Conic A B k U V X Z T) :
    L A B k U V X Z T * (A*B*L A B k U V X Z (-T)) =
      (A*B*(U*Z+V*X))^2 := by
  have a := e.base;have b := e.test
  have c : (47*k)^2*T^2=(B*V^2-A*U^2)*(B*Z^2-A*X^2) := by rw [a,b];grind
  unfold L
  rw [show (B*V*Z+A*U*X+47*k*T)*(A*B*(B*V*Z+A*U*X+47*k*(-T))) =
      A*B*((B*V*Z+A*U*X)^2-(47*k)^2*T^2) by grind,c]
  grind

theorem Conic.nonneg (e : Conic A B k U V X Z T) : 0≤L A B k U V X Z T := by
  have a := e.base;have b := e.test
  have z := Int.mul_pos (Int.mul_pos e.right e.point) e.pos
  have q := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt e.left)
    (Int.mul_nonneg (by decide : (0:Int)≤47) (Int.le_of_lt e.level))) (sq (U*T-X))
  have eq : (B*V*Z)^2-(A*U*X+47*k*T)^2=A*(47*k)*(U*T-X)^2 := by
    calc
      _ = (B*V^2)*(B*Z^2)-(A*U*X+47*k*T)^2 := by grind
      _ = _ := by rw [show B*V^2=A*U^2+47*k by omega,show B*Z^2=A*X^2+47*k*T^2 by omega];grind
  by_cases u : 0≤L A B k U V X Z T
  · exact u
  unfold L at u ⊢
  have := Int.mul_pos (show 0< -(B*V*Z+A*U*X+47*k*T) by omega)
    (show 0<B*V*Z-(A*U*X+47*k*T) by omega)
  grind
end Gap47
