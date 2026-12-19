import Plus.StepLawLabels
open Poly Gaps05
namespace Curve05
set_option maxHeartbeats 1500000
variable {p q t s : Nat} {a b c i j x y z : Int}

/-- A denominator specific to the given point, with no common
prime dividing it and the first numerator. -/
def Reduced (t : Nat) (x : Int) :=
  0<t ∧ ∀ q : Nat, IsPrime q → q∣t → ¬(q:Int)∣x

theorem Reduced.units (r : Reduced t x) (e : Equations p i j t x y z)
    (hq : IsPrime q) (u : q∣t) : ¬(q:Int)∣x ∧ ¬(q:Int)∣y ∧ ¬(q:Int)∣z := by
  have f := transfers hq e (show (q:Int)∣6*p*(t:Int)^2 by
    obtain ⟨w,k⟩ := u
    exact ⟨6*p*q*(w:Int)^2,by rw [k,Int.natCast_mul];grind⟩)
  rw [←f.2,←f.1]
  exact ⟨r.2 q hq u,r.2 q hq u,r.2 q hq u⟩

theorem Reduced.nonzero (r : Reduced t x) (e : Equations p i j t x y z)
    (hq : IsPrime q) (u : (q:Int)∣6*p*(t:Int)^2) {a : Int}
    (k : 6*i*p=(q:Int)*a) (w : ¬(q:Int)∣a) :
    ¬(q:Int)∣x ∧ ¬(q:Int)∣y ∧ ¬(q:Int)∣z := by
  have f := transfers hq e u
  rw [←f.2,←f.1]
  suffices ¬(q:Int)∣x from ⟨this,this,this⟩
  intro h
  obtain ⟨b,hb⟩ := id h
  obtain ⟨c,hc⟩ := f.1.mp h
  have g := e.one
  rw [hb,hc,k] at g
  have d : (q:Int)∣a*(t:Int)^2 :=
    ⟨c^2-b^2,Int.eq_of_mul_eq_mul_left (show (q:Int)≠0 by have := hq.1;omega) (by grind)⟩
  by_cases m : q∣t
  · exact r.2 q hq m h
  exact Zig.noSq hq (a:=(t:Int)) (fun j => m (Int.natCast_dvd_natCast.mp j)) (Zig.remove hq w d)

theorem Reduced.atThree (hp : IsPrime p) (lp : 11≤p) (r : Reduced t x) (e : Equations p i j t x y z)
    (l : 1≤i) (u : i≤2) : ¬3∣x ∧ ¬3∣y ∧ ¬3∣z := by
  have pr : IsPrime 3 := by refine ⟨by decide,?_⟩;intro k a b;rw [show k=2 by omega];decide
  apply Reduced.nonzero r e pr (a:=2*i*p) ⟨2*p*(t:Int)^2,by grind⟩ (by grind)
  intro m
  have z := Zig.remove pr (a:=2*i) (by omega) m
  have := (unitLaws hp lp).2
  omega

theorem Reduced.atPrime (hp : IsPrime p) (lp : 11≤p) (r : Reduced t x) (e : Equations p i j t x y z)
    (l : 1≤i) (u : i≤2) : ¬(p:Int)∣x ∧ ¬(p:Int)∣y ∧ ¬(p:Int)∣z := by
  apply Reduced.nonzero r e hp (a:=6*i) ⟨6*(t:Int)^2,by grind⟩ (by grind)
  intro m
  have z := Zig.remove hp (a:=6) (fun w => by have := Int.le_of_dvd (by decide : (0:Int)<6) w;omega) m
  have := Int.le_of_dvd (show 0<i by omega) z
  omega
end Curve05
