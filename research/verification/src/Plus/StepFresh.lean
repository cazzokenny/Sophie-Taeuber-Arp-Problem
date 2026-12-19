import Plus.StepOrbit
open Poly Peel Gaps05
namespace Density05
set_option maxHeartbeats 1400000
variable {A B x y z t x' t' : Int}

def coord (x t : Int) : Rat := (x.natAbs:Rat)/t

theorem coordMul (x : Int) (t : Int) (h : 0<t) : coord x t*t=x.natAbs :=
  Rat.div_mul_cancel (by have := castPos h;grind)

theorem coordPos (x t : Int) (u : ¬2∣x) (h : 0<t) : 0<coord x t :=
  Peel.small (castPos h) (by rw [coordMul x t h,Rat.zero_mul];exact Rat.natCast_pos.mpr (by omega))

theorem powCancel {m : Nat} (odd : ¬2∣x) (d : (2:Int)^m∣x*t) : (2:Int)^m∣t := by
  have g : IsPrime 2 := by refine ⟨by decide,?_⟩;intro a b c;omega
  exact Zig.removeC (a:=x) (by
    rw [Int.natAbs_pow]
    exact (Junction.cop g (fun k => odd (Int.natAbs_dvd_natAbs.mp k))).pow_left m) d

theorem fresh {m : Nat} (u : 0<t) (v : 0<t') (odd : ¬2∣x') (l : t.natAbs≤m)
    (d : (2:Int)^m∣t') : coord x t≠coord x' t' := by
  intro eq
  have h : (x'.natAbs:Int)*t=(x.natAbs:Int)*t' := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,
      ←coordMul x' t' v,←coordMul x t u,eq]
    grind
  have g := powCancel (x:=x'.natAbs) (t:=t) (m:=m) (by omega)
    (by rw [h];exact Int.dvd_mul_of_dvd_right d)
  have k := Int.natAbs_dvd_natAbs.mpr g
  rw [Int.natAbs_pow] at k
  have r := Nat.le_of_dvd (show 0<t.natAbs by omega) k
  change 2^m≤t.natAbs at r
  have := Nat.lt_two_pow_self (n:=m)
  omega

def ExistsX (A B x : Rat) :=
  ∃ y z : Rat, 0<x ∧ 0<y ∧ 0<z ∧ y^2=x^2+A ∧ z^2=x^2+B

theorem Grid.realize (q : Grid A B x y z t) : ExistsX A B (coord x t) := by
  have h := q.pos
  have id (u v k : Int) (w : v^2=u^2+k*t^2) :
      (coord v t)^2=(coord u t)^2+(k:Rat) := by
    apply canc (Rat.mul_pos (castPos h) (castPos h))
    have g := congrArg (fun s : Int => (s:Rat)) w
    simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul] at g
    rw [show coord v t^2*(t*t:Rat)=(coord v t*t)^2 by grind,
      show (coord u t^2+(k:Rat))*(t*t:Rat)=(coord u t*t)^2+k*(t:Rat)^2 by grind,
      coordMul u t h,coordMul v t h,←Rat.intCast_natCast,←Rat.intCast_natCast,
      ←Rat.intCast_pow,←Rat.intCast_pow,Int.natAbs_pow_two,Int.natAbs_pow_two,
      Rat.intCast_pow,Rat.intCast_pow]
    exact g
  exact ⟨_,_,coordPos _ _ q.ox h,coordPos _ _ q.oy h,coordPos _ _ q.oz h,
    id x y A q.eq1,id x z B q.eq2⟩

theorem arch (x : Rat) : ∃ n : Nat, x<n := by
  by_cases z : x≤0
  · exact ⟨1,by simp;grind⟩
  obtain ⟨a,b,l,_,eq⟩ := Junction.reduced (show 0≤x by grind)
  have p : (1:Rat)≤b := by simpa using Rat.natCast_le_natCast.mpr l
  have k := Rat.mul_nonneg (show 0≤x by grind) (show 0≤(b:Rat)-1 by grind)
  exact ⟨a+1,by rw [Peel.cast1];grind⟩

theorem reach {u : Rat} (h : 0<u) (r : Rat) : ∃ n : Nat, r<n*u := by
  obtain ⟨n,k⟩ := arch (r/u)
  exact ⟨n,(Rat.div_lt_iff h).mp k⟩
end Density05
