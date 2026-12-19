import Plus.StepSieve
open Poly
namespace Gaps05
set_option maxHeartbeats 1400000
variable {p q t : Nat} {a b c i j x y z : Int}

structure Equations (p : Nat) (i j : Int) (t : Nat) (x y z : Int) : Prop where
  one : y^2-x^2=6*i*p*(t:Int)^2
  two : z^2-y^2=6*j*p*(t:Int)^2

def Trial (p : Nat) (i j : Int) (t : Nat) :=
  0<t ∧ ∃ x y z, Equations p i j t x y z

def Least (p : Nat) (i j : Int) (t : Nat) :=
  0<t ∧ ∀ m, m<t → ¬Trial p i j m

theorem smaller (r : Least p i j t) (e : Equations p i j t x y z)
    (l : 1<q) (u : q∣t) (w : (q:Int)∣x) (v : (q:Int)∣y) (k : (q:Int)∣z) : False := by
  obtain ⟨m,rfl⟩ := u
  obtain ⟨a,rfl⟩ := w
  obtain ⟨b,rfl⟩ := v
  obtain ⟨c,rfl⟩ := k
  have h := r.1
  have n : 0<m := by by_cases f : m=0; · rw [f,Nat.mul_zero] at h;omega
                     omega
  have g := Nat.mul_lt_mul_of_pos_right l n
  rw [Nat.one_mul] at g
  apply r.2 m g
  have H := e.one
  have K := e.two
  rw [Int.natCast_mul] at H K
  have d : (q:Int)^2 ≠ 0 := by have := Int.mul_pos (show (0:Int)<q by omega) (show (0:Int)<q by omega);grind
  exact ⟨n,a,b,c,Int.eq_of_mul_eq_mul_left d (by grind),Int.eq_of_mul_eq_mul_left d (by grind)⟩

theorem transfers (hq : IsPrime q) (e : Equations p i j t x y z)
    (h : (q:Int)∣6*p*(t:Int)^2) : ((q:Int)∣x ↔ (q:Int)∣y) ∧ ((q:Int)∣y ↔ (q:Int)∣z) := by
  have pair {w v k : Int} (a : w^2-v^2=6*k*p*(t:Int)^2) : (q:Int)∣v ↔ (q:Int)∣w := by
    have u : (q:Int) ∣ w^2-v^2 := Zig.viaD (Int.dvd_mul_of_dvd_right (b:=k) h) (by grind)
    have z (d : Int) : (q:Int)∣d^2 ↔ (q:Int)∣d := by
      constructor
      · intro l;by_cases f : (q:Int)∣d;exact f
        exact False.elim (Zig.noSq hq f l)
      rw [show d^2=d*d by grind]
      exact fun f => Int.dvd_mul_of_dvd_left f
    rw [←z v,←z w]
    exact ⟨fun l => Zig.viaD (Int.dvd_add u l) (by grind),
      fun l => Zig.viaD (Int.dvd_sub l u) (by grind)⟩
  exact ⟨pair e.one,pair e.two⟩

theorem primitive (r : Least p i j t) (e : Equations p i j t x y z)
    (hq : IsPrime q) (u : q∣t) :
    ¬(q:Int)∣x ∧ ¬(q:Int)∣y ∧ ¬(q:Int)∣z := by
  have f := transfers hq e (show (q:Int)∣6*p*(t:Int)^2 by
    obtain ⟨w,k⟩ := u
    exact ⟨6*p*q*(w:Int)^2,by rw [k,Int.natCast_mul];grind⟩)
  rw [←f.2,←f.1]
  have z (s : (q:Int)∣x) := smaller r e hq.1 u s (f.1.mp s) (f.2.mp (f.1.mp s))
  exact ⟨z,z,z⟩

theorem nonzero (r : Least p i j t) (e : Equations p i j t x y z)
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
  · exact (primitive r e hq m).1 h
  exact Zig.noSq hq (a:=(t:Int)) (fun j => m (Int.natCast_dvd_natCast.mp j)) (Zig.remove hq w d)

theorem atThree (hp : IsPrime p) (lp : 11≤p) (r : Least p i j t) (e : Equations p i j t x y z)
    (l : 1≤i) (u : i≤2) : ¬3∣x ∧ ¬3∣y ∧ ¬3∣z := by
  have pr : IsPrime 3 := by refine ⟨by decide,?_⟩;intro k a b;rw [show k=2 by omega];decide
  apply nonzero r e pr (a:=2*i*p) ⟨2*p*(t:Int)^2,by grind⟩ (by grind)
  intro m
  have z := Zig.remove pr (a:=2*i) (by omega) m
  have := (unitLaws hp lp).2
  omega

theorem atPrime (hp : IsPrime p) (lp : 11≤p) (r : Least p i j t) (e : Equations p i j t x y z)
    (l : 1≤i) (u : i≤2) : ¬(p:Int)∣x ∧ ¬(p:Int)∣y ∧ ¬(p:Int)∣z := by
  apply nonzero r e hp (a:=6*i) ⟨6*(t:Int)^2,by grind⟩ (by grind)
  intro m
  have z := Zig.remove hp (a:=6) (fun w => by have := Int.le_of_dvd (by decide : (0:Int)<6) w;omega) m
  have := Int.le_of_dvd (show 0<i by omega) z
  omega
end Gaps05
