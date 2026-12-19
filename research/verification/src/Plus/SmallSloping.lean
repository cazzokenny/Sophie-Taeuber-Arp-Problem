import Plus.SmallHalf
open Poly Junction
namespace Few
set_option maxHeartbeats 1800000
variable {m i j : Nat} {s t q : Rat}
theorem slopeList {X Y m j : Int} (l : 4≤m) (r : m≤5) (a : 0<X) (b : 0<Y)
    (x : Y<3*X) (y : 3*X+Y<6*m) (d : j=1) (e : X*Y=9*m*j) :
    X=m ∧ Y=9 := by
  subst j
  rcases (show X=1 ∨ X=2 ∨ X=3 ∨ X=4 ∨ X=5 ∨ X=6 ∨ X=7 ∨ X=8 ∨ X=9 by omega)
    with f|f|f|f|f|f|f|f|f
  all_goals rw [f] at e;omega

theorem slopedY (l : 2≤m) (r : m≤5) (J : 0<j)
    (a : 0<s) (v : s<q) (w : q<1)
    (f : m*s*(4-2*q+s)=3*(i:Rat)) (e : m*(q^2-s^2)=3*(j:Rat)) : False := by
  have L := Rat.natCast_pos.mpr (show 0<m by omega)
  have z : 3*j<m := Rat.natCast_lt_natCast.mp (by
    have W := Rat.mul_pos (show 0<1-q by grind) (show 0<1+q by grind)
    have h := Rat.mul_pos a a
    have g := Rat.mul_lt_mul_of_pos_left (show q^2-s^2<1 by grind) L
    rw [Rat.natCast_mul,Rat.natCast_ofNat];grind)
  let x := m*(q+s)
  let y := m*(q-s)
  have V := Rat.mul_lt_mul_of_pos_left w L
  have A := Rat.mul_pos L a
  have X : 0<x := Rat.mul_pos L (by grind)
  have Y : 0<y := Rat.mul_pos L (by grind)
  let C := (4*(m:Int))
  obtain ⟨u,h,b,k⟩ := Trap.integralPair (c:=C) (a:=12*m*(i:Int)) (b:=3*m*(j:Int)) X Y
    (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat]
        have g := congrArg (fun z : Rat => m*z) e;dsimp only at g;unfold x y;grind)
    (by unfold C;simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat]
        have g := congrArg (fun z : Rat => 4*m*z) f;dsimp only at g;unfold x y;grind)
  have R : 0<u ∧ 0<h ∧ h<3*u ∧ 3*u+h<6*m := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      apply Rat.intCast_lt_intCast.mp
      simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_add,←b,←k]
      unfold x y at *;grind
  have D : u*h=9*m*j := Rat.intCast_inj.mp (by
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←b,←k]
    have g := congrArg (fun z : Rat => 3*m*z) e;dsimp only at g;unfold x y;grind)
  obtain ⟨u1,h1⟩ := slopeList (by omega) (by omega) R.1 R.2.1 R.2.2.1 R.2.2.2 (by omega) D
  have F : (3*u-h)*(8*m-u-h)=36*m*i := Rat.intCast_inj.mp (by
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_sub,←b,←k]
    have g := congrArg (fun z : Rat => 12*m*z) f;dsimp only at g;unfold x y;grind)
  rw [u1,h1] at F
  rcases (show m=4 ∨ m=5 by omega) with h|h <;> rw [h] at F <;> norm_cast at F <;> omega
#print axioms slopedY
end Few
