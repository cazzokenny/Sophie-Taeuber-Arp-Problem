import Plus.BorderLength
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


theorem eliminate (h : 0<s) (v : 0<p) (r : Int) (e : (p:Int)*k=2*s)
    (a : 3*s^2*r^2≤(p:Int)*(s+r*k)^2) : 3*(p:Int)*r^2≤((p:Int)+2*r)^2 := by
  have z := Int.mul_le_mul_of_nonneg_left a (show 0≤(p:Int) by omega)
  have w : ((p:Int)*(s+r*k))=((p:Int)+2*r)*s := by
    rw [Int.mul_add,show (p:Int)*(r*k)=r*((p:Int)*k) by grind,e];grind
  apply Int.le_of_mul_le_mul_right _ (show 0<s^2 by have := Int.mul_pos h h;grind)
  rw [show (p:Int)*((p:Int)*(s+r*k)^2)=((p:Int)*(s+r*k))^2 by grind,w] at z
  grind

theorem numerical (r : Int)
    (a : 3*119989756886297*r^2≤(119989756886297+2*r)^2) : r≤6324286 := by
  by_cases b : r≤6324286
  · exact b
  have i := sq (r-6324287)
  have e : 3*119989756886297*r^2-(119989756886297+2*r)^2 =
      359969270658887*(r-6324287)^2+4553097477695933431950*(r-6324287)+4318630613327349822138 := by grind
  omega

theorem twoPart (H : Setup p m s k t ps) (h : p=3*m+2) : (p:Int)*k=2*s := by
  have a := H.unit
  rw [Int.mul_sub,show (p:Int)=3*(m:Int)+2 by omega] at a
  rw [show (p:Int)=3*(m:Int)+2 by omega];grind

theorem chainBoundP (H : Setup 119989756886297 39996585628765 s k t ps) :
    (exceptions ps).length≤6324286 := by
  have e := twoPart H (by decide)
  have z := eliminate H.grid.side (p:=119989756886297) (by decide) _ e (chainBound H)
  exact Int.ofNat_le.mp (numerical (↑(exceptions ps).length) z)

theorem exactThreshold :
    (3: Int)*119989756886297*6324286^2≤(119989756886297+2*6324286)^2 ∧
    (119989756886297+2*6324287)^2<(3:Int)*119989756886297*6324287^2 := by decide

end Border19
