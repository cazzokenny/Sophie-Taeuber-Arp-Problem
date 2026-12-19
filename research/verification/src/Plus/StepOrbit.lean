import Plus.StepLocal
open Poly Peel Gaps05
namespace Density05
set_option maxHeartbeats 2000000

/-- Outer two shifts from the first square, in integral units. -/
structure Grid (A B x y z t : Int) : Prop where
  pos : 0<t
  even : 2∣t
  ox : ¬2∣x
  oy : ¬2∣y
  oz : ¬2∣z
  eq1 : y^2=x^2+A*t^2
  eq2 : z^2=x^2+B*t^2

def liftX (A B x t : Int) := x^4-A*B*t^4
def liftY (A B y t : Int) := y^4+A*(B-A)*t^4
def liftZ (A B z t : Int) := z^4-B*(B-A)*t^4
def denom (x y z t : Int) := 2*(x.natAbs:Int)*y.natAbs*z.natAbs*t

variable {A B x y z t : Int}
theorem oddLift {w : Int} (e : 2∣t) (f : ¬2∣x) : ¬2∣x^4+w*t^4 := by
  have u := Zig.parity x
  have v := Zig.parity (x^2)
  have g : 2∣w*t^4 := Int.dvd_trans e ⟨w*t^3,by grind⟩
  rw [show x^4=(x^2)^2 by grind];omega

theorem Grid.denomPos (q : Grid A B x y z t) : 0<denom x y z t := by
  have a := q.ox;have b := q.oy;have c := q.oz
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2)
    (by omega)) (by omega)) (by omega)) q.pos

theorem Grid.next (q : Grid A B x y z t) :
    Grid A B (liftX A B x t) (liftY A B y t) (liftZ A B z t) (denom x y z t) := by
  have d : (denom x y z t)^2=4*x^2*(x^2+A*t^2)*(x^2+B*t^2)*t^2 := by
    unfold denom
    rw [Int.mul_pow,Int.mul_pow,Int.mul_pow,Int.mul_pow,Int.natAbs_pow_two,Int.natAbs_pow_two,
      Int.natAbs_pow_two,q.eq1,q.eq2];grind
  refine ⟨q.denomPos,⟨(x.natAbs:Int)*y.natAbs*z.natAbs*t,by unfold denom;grind⟩,
    ?_,oddLift q.even q.oy,?_,?_,?_⟩
  · unfold liftX;rw [Int.sub_eq_add_neg,←Int.neg_mul];exact oddLift q.even q.ox
  · unfold liftZ;rw [Int.sub_eq_add_neg,←Int.neg_mul];exact oddLift q.even q.oz
  · unfold liftX liftY
    rw [d,show y^4=(y^2)^2 by grind,q.eq1];grind
  unfold liftX liftZ
  rw [d,show z^4=(z^2)^2 by grind,q.eq2];grind

theorem Grid.deep (q : Grid A B x y z t) (m : Nat) :
    ∃ a b c d, Grid A B a b c d ∧ (2:Int)^m∣d := by
  induction m with
  | zero => exact ⟨_,_,_,_,q,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,c,d,r,u,v⟩ := ih
    exact ⟨_,_,_,_,r.next,(a.natAbs:Int)*b.natAbs*c.natAbs*u,
      by unfold denom;rw [v,Int.pow_succ];grind⟩

theorem initial {p : Nat} {i j : Int} (h : Parameters p i j) (g : Gaps p i j) :
    ∃ a b c d, Grid (6*i*p) (6*(i+j)*p) a b c d := by
  obtain ⟨_,_,_,_,_,_,r,u⟩ := g
  obtain ⟨t,⟨l,x,y,z,e⟩,b⟩ := Zig.minimum (integral r u)
  have w := Gaps05.even (unitLaws h.prime h.large).1 e h.il h.ir h.jl h.jr
  obtain ⟨a,k,m⟩ := primitive (p:=p) (i:=i) (j:=j) ⟨l,b⟩ e
    (show IsPrime 2 by refine ⟨by decide,?_⟩;intro i a b;omega) w
  have := e.one;have := e.two
  exact ⟨x,y,z,t,by omega,by omega,a,k,m,by grind,by grind⟩
end Density05
