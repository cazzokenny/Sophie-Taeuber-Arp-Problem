import Plus.StepTangent
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1600000
variable {A B C X Y Z T : Int}

def Hit (A B C : Int) (n : Nat) := ∃ X Y Z : Int, 0<n ∧
    B*Y^2-A*X^2=282*(n:Int)^2 ∧ C*Z^2-B*Y^2=282*(n:Int)^2 ∧
    ¬47∣X ∧ ¬47∣Y ∧ ¬47∣Z

structure Primitive (A B C X Y Z T : Int) : Prop where
  pos : 0<T
  y : 0<Y
  z : 0<Z
  first : B*Y^2-A*X^2=282*T^2
  second : C*Z^2-B*Y^2=282*T^2
  ux : ¬47∣X
  uy : ¬47∣Y
  uz : ¬47∣Z
  reduced : ∀ q : Nat, 1<q → (q:Int)∣X → (q:Int)∣Y → (q:Int)∣Z → (q:Int)∣T → False

theorem hit {n : Nat} (e : Hit A B C n) :
    ∃ x y z t, Primitive A B C x y z t := by
  obtain ⟨m,⟨x,y,z,l,u,v,s,w,h⟩,r⟩ := Zig.minimum (P:=Hit A B C) ⟨n,e⟩
  have abs (a : Int) (t : ¬47∣a) : 0<(↑a.natAbs:Int) ∧ ¬47∣(↑a.natAbs:Int) := by
    have a1 : a≠0 := by intro k;rw [k] at t;exact t (Int.dvd_zero _)
    exact ⟨by omega,by omega⟩
  refine ⟨x,y.natAbs,z.natAbs,m,Int.natCast_pos.mpr l,(abs y w).1,(abs z h).1,
    by rw [Int.natAbs_pow_two,u],by rw [Int.natAbs_pow_two,Int.natAbs_pow_two,v],
    s,(abs y w).2,(abs z h).2,?_⟩
  intro q qp dx dy dz dt
  obtain ⟨b,vb⟩ := Int.natCast_dvd_natCast.mp dt
  have f : 0<b := by by_cases j : b=0; · rw [j,Nat.mul_zero] at vb;omega
                     omega
  have a := Nat.mul_lt_mul_of_pos_right qp f
  rw [Nat.one_mul,←vb] at a
  obtain ⟨x',e1⟩ := dx
  obtain ⟨y',e2⟩ := (Int.natAbs_dvd_natAbs.mp (Int.natCast_dvd_natCast.mp dy) : (q:Int)∣y)
  obtain ⟨z',e3⟩ := (Int.natAbs_dvd_natAbs.mp (Int.natCast_dvd_natCast.mp dz) : (q:Int)∣z)
  rw [vb,Int.natCast_mul,e1,e2] at u
  rw [vb,Int.natCast_mul,e2,e3] at v
  have ne : (q:Int)^2≠0 := Int.ne_of_gt (Int.pow_pos (by omega))
  exact r b a ⟨x',y',z',f,Int.eq_of_mul_eq_mul_left ne (by grind),
    Int.eq_of_mul_eq_mul_left ne (by grind),
    fun g => s (by rw [e1];exact Int.dvd_mul_of_dvd_right g),
    fun g => w (by rw [e2];exact Int.dvd_mul_of_dvd_right g),
    fun g => h (by rw [e3];exact Int.dvd_mul_of_dvd_right g)⟩

theorem Primitive.common (e : Primitive A B C X Y Z T)
    (a : Smooth A) (b : Smooth B) (c : Smooth C) :
    Prim Y T ∧ Prim Z T := by
  have both (q : Nat) (hp : IsPrime q) (l : 3<q) (t : (q:Int)∣T) :
      ((q:Int)∣Y ↔ (q:Int)∣Z) ∧ ¬(q:Int)∣Y := by
    have g := e.first;have h := e.second
    have d : (q:Int)∣282*T^2 :=
      Zig.viaD (Int.dvd_mul_of_dvd_right (b:=282*T) t) (by grind)
    have y (k : (q:Int)∣Y) : (q:Int)∣B*Y^2 :=
      Zig.viaD (Int.dvd_mul_of_dvd_right (b:=B*Y) k) (by grind)
    have z (k : (q:Int)∣Y) : (q:Int)∣Z :=
      sqDvd hp (Zig.remove hp (c _ hp l) (Zig.viaD (Int.dvd_add d (y k)) (by grind)))
    refine ⟨⟨z,fun k => ?_⟩,fun k => ?_⟩
    · have f : (q:Int)∣C*Z^2 := Zig.viaD (Int.dvd_mul_of_dvd_right (b:=C*Z) k) (by grind)
      exact sqDvd hp (Zig.remove hp (b _ hp l) (Zig.viaD (Int.dvd_sub f d) (by grind)))
    have x := sqDvd hp (a:=X) (Zig.remove hp (a _ hp l) (Zig.viaD (Int.dvd_sub (y k) d) (by grind)))
    exact e.reduced q hp.1 x k (z k) t
  exact ⟨fun q hp l k t => (both q hp l t).2 k,
    fun q hp l k t => (both q hp l t).2 ((both q hp l t).1.mpr k)⟩

theorem u47 {a z : Int} (m : ¬47∣a) (h : ¬47∣z) : ¬47∣a*z :=
  fun b => h (Zig.remove prime47 m b)
theorem sm1 : Smooth 1 := smallUnit (by decide) (by decide)
theorem sm2 : Smooth 2 := smallUnit (by decide) (by decide)
theorem sm3 : Smooth 3 := smallUnit (by decide) (by decide)
theorem sm6 : Smooth 6 := sm2.mul sm3
theorem sm12 : Smooth 12 := sm2.mul sm6
end Gap47
