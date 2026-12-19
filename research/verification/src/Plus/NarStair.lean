import Plus.NarAlternating
namespace Strip
open Poly Patch15 Narrow
set_option maxHeartbeats 2200000
variable {p : Nat} {A x y d : Int} {n : Nat}

/-- Divide one of the two available dimensions by the current weight.
    The remaining sides still contain the next factorial. -/
theorem divide (a : 0<x) (b : fac (n+2)∣x) (e : x*y=((n:Int)+2)*A) :
    ∃ d, 0<d ∧ x=((n:Int)+2)*d ∧ d*y=A ∧ fac (n+1)∣x-d := by
  obtain ⟨h,t⟩ := b
  rw [fac,Int.natCast_add,Int.natCast_one] at t
  let d := fac (n+1)*h
  have z : x=((n:Int)+2)*d := by unfold d;grind
  have l : 0<d := Int.lt_of_mul_lt_mul_left (a:=(n:Int)+2) (by grind) (by omega)
  exact ⟨d,l,z,Int.eq_of_mul_eq_mul_left (show (n:Int)+2≠0 by omega) (by grind),
    ⟨((n:Int)+1)*h,by unfold d;grind⟩⟩

theorem stair (hp : IsPrime p) (v : n+2<p) (a : 0<x) (b : 0<y)
    (q : Different p x y) (f : fac (n+2)∣x) (g : fac (n+2)∣y)
    (e : x*y=((n:Int)+2)*A) : Almost p A x y n := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨d,l,h,t,_⟩ := divide a f e
    refine initial l b t (by simpa using h) ?_
    have z := divPart (d:=d) hp (by decide : (0:Int)<2) (by omega)
    rw [show x=2*d by simpa using h]
    exact z.symm
  | succ n ih =>
    obtain ⟨d,l,h,t,u⟩ := divide a f e
    rw [Int.natCast_add,Int.natCast_one] at h
    have j : x-d=((n:Int)+2)*d := by grind
    have z1 : (p:Int)∣d ↔ (p:Int)∣x := by
      rw [h];exact (divPart hp (by omega) (by omega)).symm
    have z2 : (p:Int)∣x-d ↔ (p:Int)∣x := by
      rw [j];exact (divPart hp (by omega) (by omega)).trans z1
    have c : 0<x-d := by rw [j];exact Int.mul_pos (by omega) l
    apply longer l b (by omega) t q z1 z2
    have q1 : Different p y (x-d) := by
      unfold Different at q ⊢;rw [z2,q];simp
    have y1 : fac (n+2)∣y := Int.dvd_trans (Int.dvd_mul_left _ _) (by rw [fac] at g;exact g)
    exact ih (by omega) b c q1 y1 u (by rw [j,Int.mul_comm y _,Int.mul_assoc,t])
end Strip
