import Plus.StepCurve
open Poly Peel Gaps05 Density05
namespace Curve05
set_option maxHeartbeats 1800000
variable {x y z X : Rat} {p : Nat} {i j : Int}

theorem coordSc {x : Rat} {a t : Int} (h : sc t x a) (l : 0<t) (u : 0<x) :
    coord a t=x := by
  apply canc (castPos l)
  rw [coordMul _ _ l,←Rat.intCast_natCast,Int.natAbs_of_nonneg (Int.le_of_lt (h.pos l u)),h]

theorem gridOfRun (h : Parameters p i j) (e : Run (left p i) (right p i j) x y z) :
    ∃ a b c t, Grid (6*i*p) (6*(i+j)*p) a b c t ∧ coord a t=x := by
  let f (n : Nat) := if n=0 then x else if n=1 then y else z
  obtain ⟨m,F,s⟩ := Zig.scales f 2
  have a : sc m x (F 0) := s.atI (by decide : 0≤2)
  have b : sc m y (F 1) := s.atI (by decide : 1≤2)
  have c : sc m z (F 2) := s.atI (by decide : 2≤2)
  have eq1 : (F 1)^2=(F 0)^2+6*i*p*(m:Int)^2 := by
    apply Rat.intCast_inj.mp
    unfold sc at a b
    simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,
      Rat.intCast_natCast,a,b]
    have q := e.first;unfold left at q;grind
  have eq2 : (F 2)^2=(F 0)^2+6*(i+j)*p*(m:Int)^2 := by
    apply Rat.intCast_inj.mp
    unfold sc at a c
    simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,
      Rat.intCast_natCast,a,c]
    have q := e.last;unfold right at q;grind
  have r : Equations p i j m (F 0) (F 1) (F 2) := ⟨by grind,by grind⟩
  have d := Gaps05.even (unitLaws h.prime h.large).1 r h.il h.ir h.jl h.jr
  have w : ¬2∣F 0 := by
    intro q
    have u := Zig.parity (F 1);have v := Zig.parity (F 2);have t := Zig.parity (F 0)
    have eq : 2∣6*i*p*(m:Int)^2 := ⟨3*i*p*(m:Int)^2,by grind⟩
    have eq' : 2∣6*(i+j)*p*(m:Int)^2 := ⟨3*(i+j)*p*(m:Int)^2,by grind⟩
    apply s.prim 2 (by decide) d
    intro n
    rw [←s.flat n]
    rcases (show min n 2=0 ∨ min n 2=1 ∨ min n 2=2 by omega) with j|j|j <;> rw [j] <;> omega
  have u := transfers (q:=2) (by refine ⟨by decide,?_⟩;intro d l k;omega) r
    ⟨3*p*(m:Int)^2,by grind⟩
  have v : ¬2∣F 1 := fun t => w (u.1.mpr t)
  have t : ¬2∣F 2 := fun t => v (u.2.mpr t)
  have l := s.pos
  exact ⟨_,_,_,_,⟨Int.natCast_pos.mpr l,by omega,w,v,t,eq1,eq2⟩,coordSc a (by omega) e.x0⟩

theorem coordSq (a t : Int) (l : 0<t) : coord a t^2*(t:Rat)^2=↑(a^2:Int) := by
  rw [show coord a t^2*(t:Rat)^2=(coord a t*t)^2 by grind,coordMul a t l,
    ←Rat.intCast_natCast,←Rat.intCast_pow,Int.natAbs_pow_two]
end Curve05
