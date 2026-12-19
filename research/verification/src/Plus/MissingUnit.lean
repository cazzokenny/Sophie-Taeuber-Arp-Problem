import Plus.ZigPrime
open Poly
namespace Shapes10
set_option maxHeartbeats 1200000

variable {p j : Nat} {x y A : Int}

theorem dropUnit (hp : IsPrime p) (h : ¬ (p:Int) ∣ x)
    (d : (p:Int)^j ∣ x*y) : (p:Int)^j ∣ y := by
  have c := Junction.cop hp (n:=x.natAbs) (fun a => h (Int.natAbs_dvd_natAbs.mp a))
  apply Int.natAbs_dvd_natAbs.mp
  have z := Int.natAbs_dvd_natAbs.mpr d
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at z ⊢
  exact (c.pow_left j).dvd_of_dvd_mul_left z

/-- The factor two keeps the same code valid at the prime two. -/
theorem signed (hp : IsPrime p) (unit : ¬ (p:Int) ∣ y)
    (d : (p:Int)^j ∣ (x-y)*(x+y)) :
    (p:Int)^j ∣ 2*(x-y) ∨ (p:Int)^j ∣ 2*(x+y) := by
  by_cases u : (p:Int) ∣ x-y
  · by_cases v : (p:Int) ∣ x+y
    · have z : (p:Int) ∣ 2 := Zig.remove hp unit (by
        rw [show y*2=(x+y)-(x-y) by grind]; exact Int.dvd_sub v u)
      have := hp.1
      have l := Nat.le_of_dvd (by decide : 0<2) ((Int.natCast_dvd_natCast (n:=2)).mp z)
      have a : p=2 := by omega
      obtain ⟨r,b⟩ := u
      obtain ⟨s,c⟩ := v
      have e : y=s-r := by rw [a] at b c;omega
      by_cases w : (p:Int) ∣ r
      · have f : ¬ (p:Int) ∣ s := fun t => unit (by rw [e];exact Int.dvd_sub t w)
        left
        apply dropUnit hp f
        rw [show s*(2*(x-y))=(x-y)*(x+y) by rw [c,a];grind];exact d
      right
      apply dropUnit hp w
      rw [show r*(2*(x+y))=(x-y)*(x+y) by rw [b,a];grind];exact d
    exact .inl (Int.dvd_mul_of_dvd_right (dropUnit hp v (by rw [Int.mul_comm];exact d)) )
  exact .inr (Int.dvd_mul_of_dvd_right (dropUnit hp u d))

def Root (p : Nat) (A : Int) (j : Nat) (x : Int) := (p:Int)^j ∣ A+x^2

noncomputable def reference (p : Nat) (A : Int) (j : Nat) : Int := by
  classical
  exact if h : ∃ y, Root p A j y then Classical.choose h else 0

def LeftSign (p : Nat) (A : Int) (j : Nat) (x : Int) :=
  (p:Int)^j ∣ 2*(x-reference p A j)

theorem leading (h : Root p A j x) (l : 0<j) : (p:Int) ∣ A+x^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  apply Int.dvd_trans _ h
  rw [Int.pow_succ]
  exact Int.dvd_mul_left _ _

theorem other (hp : IsPrime p) (l : 0<j) (u : ¬ (p:Int) ∣ A)
    (h : Root p A j x) (f : ¬ LeftSign p A j x) :
    (p:Int)^j ∣ 2*(x+reference p A j) := by
  have r : Root p A j (reference p A j) := by
    unfold reference;rw [dif_pos (show ∃ y, Root p A j y from ⟨_,h⟩)]
    exact Classical.choose_spec _
  have un : ¬ (p:Int) ∣ reference p A j := by
    intro t;apply u
    have b := Int.dvd_sub (leading r l) (Int.dvd_mul_of_dvd_left (c:=reference p A j) t)
    rwa [show A+reference p A j^2-reference p A j*reference p A j=A by grind] at b
  apply Or.resolve_left (signed (x:=x) (j:=j) hp un _) f
  rw [show (x-reference p A j)*(x+reference p A j)=(A+x^2)-(A+reference p A j^2) by grind]
  exact Int.dvd_sub h r

theorem sameSign (hp : IsPrime p) (l : 0<j) (u : ¬ (p:Int) ∣ A)
    (h : Root p A j x) (k : Root p A j y)
    (e : LeftSign p A j x ↔ LeftSign p A j y) : (p:Int)^j ∣ 2*(x-y) := by
  by_cases b : LeftSign p A j x
  · rw [show 2*(x-y)=2*(x-reference p A j)-2*(y-reference p A j) by grind]
    exact Int.dvd_sub b (e.mp b)
  rw [show 2*(x-y)=2*(x+reference p A j)-2*(y+reference p A j) by grind]
  exact Int.dvd_sub (other hp l u h b) (other hp l u k (mt e.mpr b))
end Shapes10
