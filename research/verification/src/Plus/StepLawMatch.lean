import Plus.StepLawCards
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1800000
variable {p : Nat} {a b : Int}

theorem scaleSq (hp : IsPrime p) (u : ¬(p:Int)∣b) :
    (∃ x : Int, (p:Int)∣a-b*x^2) ↔ Sq p (a*b) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨b*x,Zig.viaD (Int.dvd_mul_of_dvd_left (c:=b) h) (by grind)⟩
  rintro ⟨y,e⟩
  obtain ⟨x,h⟩ := solve hp u y
  exact ⟨x,Zig.remove hp u (Zig.viaD (Int.dvd_sub e (congrPow h 2)) (by grind))⟩

def Tiny (a : Int) := -4≤a ∧ a≤4 ∧ a≠0

theorem tinyUnit (lp : 11≤p) (t : Tiny a) : ¬(p:Int)∣a := by
  unfold Tiny at t
  exact fun e => t.2.2 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega))

theorem classUnit (lp : 11≤p) (t : b∈classes) : ¬(p:Int)∣b := by
  simp [classes] at t
  intro e
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega)
  omega

theorem tinySign (hp : IsPrime p) (lp : 11≤p) (t : Tiny a) :
    (p:Int)∣a^(p/2)-sign (p%24) (norm a) := by
  have u := tinyUnit lp t
  unfold Tiny at t
  unfold norm
  split
  · exact readSign hp lp u (by decide) (v:=2) (by omega)
  split
  · exact readSign hp lp u (by decide) (v:=2) (by omega)
  exact symbol hp lp (by simp [classes];omega)

theorem matchesClass (hp : IsPrime p) (lp : 11≤p) (t : Tiny a) (v : b∈classes) :
    (∃ x : Int, (p:Int)∣a-b*x^2) ↔ good (p%24) a b=true := by
  have u := tinyUnit lp t
  have w := classUnit lp v
  rw [good,beq_iff_eq]
  constructor
  · rintro ⟨x,h⟩
    have z : ¬(p:Int)∣b*x^2 := fun e => u (Zig.viaD (Int.dvd_add h e) (by grind))
    exact sameSign lp h (tinySign hp lp t) (readSign hp lp z v rfl)
  intro k
  rw [scaleSq hp w,euler hp (unitLaws hp lp).1 (unitMul hp u w),Int.mul_pow]
  have e := multi (tinySign hp lp t) (symbol hp lp v)
  rw [k] at e
  rcases absSign (p%24) b with s|s <;> rw [s] at e <;> exact e

theorem realizes (hp : IsPrime p) (lp : 11≤p) (t : Tiny a) (v : b∈classes)
    (e : good (p%24) a b=true) : AllPowers p b a :=
  liftOdd hp (by omega) (classUnit lp v) (tinyUnit lp t) ((matchesClass hp lp t v).mpr e)
end Local05
