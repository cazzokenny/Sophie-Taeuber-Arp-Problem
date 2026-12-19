import Plus.StepCongruent
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1600000

def Smooth (n : Int) := ∀ q : Nat, IsPrime q → 3<q → ¬(q:Int)∣n
def Separated (a b : Int) :=
  ∀ q : Nat, IsPrime q → 3<q → (q:Int)∣a → ¬(q:Int)∣b
def PositiveClass (a : Int) := ∃ d u : Int, (d=1 ∨ d=2 ∨ d=3 ∨ d=6) ∧ a=d*u^2

variable {a b k x : Int} {q : Nat}
theorem sq (a : Int) : 0≤a^2 := by
  rw [←Int.natAbs_pow_two];exact Int.pow_nonneg (by omega)
theorem sqDvd (h : IsPrime q) (e : (q:Int)∣a^2) : (q:Int)∣a := by
  by_cases g : (q:Int)∣a
  · exact g
  exact False.elim (Zig.noSq h g e)
theorem smallUnit {k : Int} (z : 0<k) (l : k≤3) : Smooth k := by
  intro q _ t d
  have := Int.le_of_dvd z d;omega
theorem Smooth.mul (f : Smooth a) (g : Smooth b) : Smooth (a*b) :=
  fun q h t d => g q h t (Zig.remove h (f q h t) d)
theorem times (h : PositiveClass a) (g : k=2 ∨ k=3) : PositiveClass (k*a) := by
  obtain ⟨d,u,j,rfl⟩ := h
  rcases g with rfl|rfl <;> rcases j with rfl|rfl|rfl|rfl
  · exact ⟨2,u,by decide,by grind⟩
  · exact ⟨1,2*u,by decide,by grind⟩
  · exact ⟨6,u,by decide,by grind⟩
  · exact ⟨3,2*u,by decide,by grind⟩
  · exact ⟨3,u,by decide,by grind⟩
  · exact ⟨6,u,by decide,by grind⟩
  · exact ⟨1,3*u,by decide,by grind⟩
  exact ⟨2,3*u,by decide,by grind⟩

theorem quotient {k b a : Int} (z : 0<a) (l : 1<k) (e : a=k*b) :
    0<b ∧ b.natAbs<a.natAbs := by
  have d : 0<b := Int.lt_of_mul_lt_mul_left (a:=k) (by rw [Int.mul_zero,←e];omega) (by omega)
  have := Int.mul_lt_mul_of_pos_right l d
  rw [Int.one_mul] at this
  omega

theorem support (l : 0<a) (e : a*b=x^2) (w : Separated a b) :
    PositiveClass a := by
  suffices ∀ n : Nat, ∀ a b x : Int, a.natAbs=n → 0<a → a*b=x^2 → Separated a b →
      PositiveClass a from this _ _ _ _ rfl l e w
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b x f l e w
    by_cases z : a=1
    · exact ⟨1,1,by decide,by rw [z];decide⟩
    obtain ⟨q,h,t⟩ := primeFactor (show 1<a.natAbs by omega)
    have d : (q:Int)∣a := Int.natAbs_dvd_natAbs.mp t
    have u := h.1
    obtain ⟨c,r⟩ := id d
    have y := quotient l (show 1<(q:Int) by omega) r
    by_cases big : 3<q
    · obtain ⟨v,g⟩ := sqDvd h (Zig.viaD (Int.dvd_mul_of_dvd_left (c:=b) d) e)
      have nb := w q h big d
      have m : c*b=(q:Int)*v^2 := by
        apply Int.eq_of_mul_eq_mul_left (show (q:Int)≠0 by omega)
        rw [r,g] at e;grind
      obtain ⟨s,k⟩ := Zig.remove h nb (b:=c) ⟨v^2,by grind⟩
      have z1 := quotient y.1 (show 1<(q:Int) by omega) k
      have g1 : s*b=v^2 := Int.eq_of_mul_eq_mul_left (show (q:Int)≠0 by omega) (by rw [k] at m;grind)
      have t1 : Separated s b := by
        intro p f l d
        exact w _ f l (Int.dvd_trans d ⟨(q:Int)^2,by rw [r,k];grind⟩)
      obtain ⟨o,i,j,eq⟩ := ih _ (show s.natAbs<n by omega) s b v rfl z1.1 g1 t1
      exact ⟨o,q*i,j,by rw [r,k,eq];grind⟩
    have t1 : Separated c (q*b) := by
      intro p hp lp k m
      exact w _ hp lp (Int.dvd_trans k ⟨q,by rw [r,Int.mul_comm]⟩)
        (Zig.remove hp (smallUnit (show 0<(q:Int) by omega) (by omega) _ hp lp) m)
    have g1 : c*(q*b)=x^2 := by rw [r] at e;grind
    rw [r]
    exact times (ih _ (show c.natAbs<n by omega) c _ _ rfl y.1 g1 t1) (by omega)
end Gap47
