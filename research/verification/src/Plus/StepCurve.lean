import Plus.StepFormula
open Poly Peel Gaps05 Density05
namespace Curve05
set_option maxHeartbeats 1700000

def left (p : Nat) (i : Int) : Rat := 6*i*p
def right (p : Nat) (i j : Int) : Rat := 6*(i+j)*p

def On (A B X Y : Rat) := Y^2=X*(X+A)*(X+B)
def Ordinary (p : Nat) (i j : Int) :=
  ∃ X Y, On (left p i) (right p i j) X Y ∧ Y≠0
def slope (A B X Y : Rat) := (3*X^2+2*(A+B)*X+A*B)/(2*Y)
def tangent (A B X Y : Rat) := (slope A B X Y)^2-A-B-2*X
def twice (A B X : Rat) := (X^2-A*B)^2/(4*(X*(X+A)*(X+B)))
def roots (A B X Y : Rat) := (X^2-A*B)/(2*Y)

variable {A B X Y : Rat} {p : Nat} {i j : Int}
theorem double (e : On A B X Y) (n : Y≠0) :
    tangent A B X Y=twice A B X ∧ twice A B X=(roots A B X Y)^2 := by
  have a : 2*Y≠0 := by grind
  have b : 0<Y*Y := by
    by_cases l : 0<Y
    · exact Rat.mul_pos l l
    have := Rat.mul_pos (show 0< -Y by grind) (show 0< -Y by grind);grind
  have d : 0<4*Y^2 := by grind
  unfold On at e
  have h : (2*Y)*(2*Y)=4*Y^2 := by grind
  have m (u : Rat) : (u/(2*Y))^2*(4*Y^2)=u^2 := by
    rw [show (u/(2*Y))^2*(4*Y^2)=(u/(2*Y)*(2*Y))^2 by grind,Rat.div_mul_cancel a]
  unfold tangent twice slope roots
  rw [←e]
  constructor <;> apply canc d
  · rw [show ∀ a : Rat, (a-A-B-2*X)*(4*Y^2)=a*(4*Y^2)-(A+B+2*X)*(4*Y^2) by intro a;grind,m,Rat.div_mul_cancel (by grind)]
    rw [e];grind
  rw [m,Rat.div_mul_cancel (by grind)]

theorem complementary (e : On A B X Y) (n : Y≠0) :
    ((X^2+2*A*X+A*B)/(2*Y))^2=(roots A B X Y)^2+A := by
  have h : 0<2*Y*(2*Y) := by
    by_cases l : 0<2*Y
    · exact Rat.mul_pos l l
    have := Rat.mul_pos (show 0< -(2*Y) by grind) (show 0< -(2*Y) by grind);grind
  have m (u : Rat) : (u/(2*Y))^2*(2*Y*(2*Y))=u^2 := by
    rw [show (u/(2*Y))^2*(2*Y*(2*Y))=(u/(2*Y)*(2*Y))^2 by grind,
      Rat.div_mul_cancel (by grind)]
  apply canc h
  unfold roots
  rw [Rat.add_mul,m,m,show A*(2*Y*(2*Y))=4*A*Y^2 by grind,e]
  grind

theorem nonzeroRoot (h : Parameters p i j) {x y : Rat}
    (g : y^2=x^2+left p i) : x≠0 := by
  intro z
  have ip := h.il
  have ir := h.ir
  have lp := h.large
  have p1 := Rat.natCast_pos.mpr (show 0<p by omega)
  have i1 := Rat.intCast_lt_intCast.mpr (show (0:Int)<i by omega)
  have k : 0<(i:Rat) := by simpa using i1
  have r := Rat.mul_pos k p1
  unfold left at g
  rw [z] at g
  have a := mag_pos y (by grind)
  have t := Rat.div_mul_cancel (a:=mag y) (show (p:Rat)≠0 by grind)
  apply Trap.noTriangle h.prime lp
  refine ⟨i.toNat,mag y/p,by omega,by omega,Peel.small p1 (by grind),canc p1 ?_⟩
  rw [show p*(mag y/p)^2*p=(mag y/p*p)^2 by grind,t,mag_sq,g,
    ←Rat.intCast_natCast i.toNat,Int.toNat_of_nonneg (by omega)]
  grind

theorem fromOrdinary (h : Parameters p i j) (f : On (left p i) (right p i j) X Y) (n : Y≠0) :
    ∃ x y z, Run (left p i) (right p i j) x y z ∧ x^2=twice (left p i) (right p i j) X := by
  let A := left p i
  let B := right p i j
  let r := roots A B X Y
  let v := (X^2+2*A*X+A*B)/(2*Y)
  let w := (X^2+2*B*X+B*A)/(2*Y)
  have u : v^2=r^2+A := complementary f n
  have l : w^2=r^2+B := by
    have k := complementary (A:=B) (B:=A) (X:=X) (Y:=Y)
      (by unfold On at *; change Y^2=X*(X+A)*(X+B) at f;grind) n
    unfold roots at k;rw [Rat.mul_comm B A] at k
    unfold w r roots;rw [Rat.mul_comm B A];exact k
  have d := nonzeroRoot h u
  have a : 0<r^2 := by
    by_cases t : 0<r
    · have := Rat.mul_pos t t;grind
    have := Rat.mul_pos (show 0< -r by grind) (show 0< -r by grind);grind
  have t1 := shifts h
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast] at t1
  change 1≤A ∧ A<B at t1
  have pos (x y : Rat) (w : 0<x) (n : 1≤y) : 0<x+y := by grind
  have p2 : 1≤B := Rat.le_trans t1.1 (Rat.le_of_lt t1.2)
  exact ⟨mag r,mag v,mag w,⟨mag_pos _ a,mag_pos _ (by rw [u];exact pos _ _ a t1.1),mag_pos _ (by rw [l];exact pos _ _ a p2),
    by rw [mag_sq,mag_sq,u],by rw [mag_sq,mag_sq,l]⟩,by rw [mag_sq];exact (double f n).2.symm⟩

theorem pointIff (h : Parameters p i j) : Ordinary p i j ↔ Gaps p i j := by
  constructor
  · rintro ⟨X,Y,f,n⟩
    obtain ⟨x,y,z,r,_⟩ := fromOrdinary h f n
    have a := r.first;have b := r.last;unfold left at a;unfold right at b
    exact ⟨x,y,z,r.x0,r.y0,r.z0,by grind,by grind⟩
  rintro ⟨x,y,z,a,b,c,u,v⟩
  refine ⟨x^2,x*y*z,?_,Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos a b) c)⟩
  unfold On left right
  rw [show x^2+6*i*p=y^2 by grind,show x^2+6*((i:Rat)+j)*p=z^2 by grind]
  grind
end Curve05
