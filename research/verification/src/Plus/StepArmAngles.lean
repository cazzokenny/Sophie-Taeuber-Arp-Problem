import Plus.StepArmSlope
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {a b d c : Nat}

structure Rigid (s : Int) (k n : Nat) (w h : Int) : Prop where
  lower : 4≤n
  upper : n≤5
  left : 6*s^2≤(k:Int)*w^2
  right : 6*s^2≤(k:Int)*h^2
  five : n=5 → 12*s^2≤(k:Int)*w^2 ∧ 12*s^2≤(k:Int)*h^2
  diag : ∀ v : Int,0<v → v^2≠w^2+h^2

theorem Rigid.swap {n : Nat} (m : Rigid s k n w h) : Rigid s k n h w :=
  ⟨m.lower,m.upper,m.right,m.left,fun e => (m.five e).symm,
    fun v a e => m.diag v a (by rw [e,Int.add_comm])⟩

theorem floorSide {m : Nat} (p : 0<d) (l : m*d^2≤k*a^2) (e : (d:Int)*w=a*s) :
    (m:Int)*s^2≤(k:Int)*w^2 := by
  have h : (m:Int)*d^2≤(k:Int)*a^2 := by exact_mod_cast l
  have y : 0≤s^2 := by
    rcases Int.le_total s 0 with u|u
    · have := Int.mul_nonneg (show 0≤-s by omega) (show 0≤-s by omega);grind
    rw [Int.pow_succ,Int.pow_one];exact Int.mul_nonneg u u
  have z := Int.mul_le_mul_of_nonneg_right h y
  have f := congrArg (fun x : Int => (k:Int)*x^2) e;dsimp only at f
  have g : 0<(d:Int)^2 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos (by omega) (by omega)
  exact Int.le_of_mul_le_mul_left (a:=(d:Int)^2) (by grind) g

theorem between {v n : Int} (l : (c:Int)^2<n) (r : n<((c:Int)+1)^2) (e : v^2=n) : False := by
  have d : v<(c:Int)+1 ∧ -(c:Int)-1<v := by
    constructor
    · apply Classical.byContradiction;intro h
      have y := Int.mul_nonneg (show 0≤v-(c:Int)-1 by omega) (show 0≤v+(c:Int)+1 by omega)
      grind
    apply Classical.byContradiction;intro h
    have y := Int.mul_nonneg (show 0≤-v-(c:Int)-1 by omega) (show 0≤-v+(c:Int)+1 by omega)
    grind
  have := Int.mul_nonneg (show 0≤(c:Int)-v by omega) (show 0≤(c:Int)+v by omega)
  grind

theorem rigidOf {n : Nat} (z : 0<s) (p : 0<d) (u : 4≤n) (v : n≤5)
    (l : 6*d^2≤k*a^2) (r : 6*d^2≤k*b^2)
    (f : n=5 → 12*d^2≤k*a^2 ∧ 12*d^2≤k*b^2)
    (lo : (c:Int)^2<(a:Int)^2+b^2) (hi : (a:Int)^2+b^2<((c:Int)+1)^2)
    (A : (d:Int)*w=a*s) (B : (d:Int)*h=b*s) : Rigid s k n w h := by
  refine ⟨u,v,floorSide p l A,floorSide p r B,
    fun g => ⟨floorSide p (f g).1 A,floorSide p (f g).2 B⟩,?_⟩
  intro y Y H
  let x := ((d*y:Int):Rat)/s
  have t := castPos z
  have m : x*s=((d*y:Int):Rat) := Rat.div_mul_cancel (by grind)
  have P := castPos (Int.mul_pos (show (0:Int)<d by omega) Y)
  apply Exists.elim (Trap.positiveRoot (x:=x) (small t (by grind)) ((a:Int)^2+b^2) ?_)
    (fun _ h => between lo hi h)
  have e : ((d:Int)*y)^2=((a:Int)^2+b^2)*s^2 := by
    have U := congrArg (fun n : Int => n^2) A
    have V := congrArg (fun n : Int => n^2) B
    have T := congrArg (fun n : Int => (d:Int)^2*n) H
    dsimp only at U V T;grind
  have j := congrArg (fun n : Int => (n:Rat)) e
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_add] at m j ⊢
  rw [←m] at j
  apply canc (Rat.mul_pos t t);grind

end Arm05
