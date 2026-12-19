import Plus.StepLawDescent
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1350000
variable {p a b : Nat} {d e f i j : Int}

theorem smallDenominator (h : Free d) (u : 0<b) (v : a.Coprime b)
    (eq : d*(a:Int)^2=e*(b:Int)^2) : b=1 := by
  by_cases l : 1<b
  · obtain ⟨q,k,w⟩ := primeFactor l
    obtain ⟨m,r⟩ := w
    have z : (q:Int)^2∣d*(a:Int)^2 := by
      rw [eq,r,Int.natCast_mul];exact ⟨e*m^2,by grind⟩
    have g := (twoLevels k (h q k) (Int.dvd_trans (baseDiv (by decide : 0<2)) z)).1.mp z
    have c := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp g) (show q∣b from ⟨m,r⟩)
    rw [v.gcd_eq_one] at c
    have := Nat.eq_one_of_dvd_one c
    have := k.1;omega
  omega

theorem uniqueSquarefree (hd : Free d) (he : Free e) (x : Rat) (t : (d:Rat)*x^2=e) : d=e := by
  let y := if 0≤x then x else -x
  have pos : 0≤y := by unfold y;split <;> grind
  have w : y^2=x^2 := by unfold y;split <;> grind
  obtain ⟨a,b,l,v,k⟩ := Junction.reduced pos
  have eq : d*(a:Int)^2=e*(b:Int)^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast]
    rw [←k,←t,←w];grind
  have b₁ := smallDenominator hd l v eq
  have z : 0<a := by
    by_cases m : a=0
    · rw [m,b₁] at eq
      have u : e=0 := by simpa using eq.symm
      exact False.elim (he _ two (u.symm ▸ Int.dvd_zero _))
    omega
  have a₁ := smallDenominator he z v.symm eq.symm
  simpa [a₁,b₁] using eq

theorem productClass (k : Parameters p i j) (h : Soluble p i j d e f) :
    ∃ b : Int, 0<b ∧ d*e*f=6*p*b^2 := by
  have all : ∀ t∈deck, ∃ m∈([1,2,3,6]:List Int), t.a*t.b*t.c=6*m^2 := by decide +kernel
  obtain ⟨t,w,r⟩ := parametrize k h
  have g := (List.mem_filter.mp w).1
  obtain ⟨m,u,v⟩ := all _ g
  have lm : 0<m := by simp at u;omega
  have l := k.large
  have z := (shape g).2.2.2
  simp only [triple,Prod.mk.injEq] at r
  rw [←r.1,←r.2.1,←r.2.2]
  rcases (show t.slot=0 ∨ t.slot=1 ∨ t.slot=2 ∨ t.slot=3 by omega) with s|s|s|s <;>
    simp [Ticket.d,Ticket.e,Ticket.f,attach,s]
  · exact ⟨m,lm,by grind⟩
  · exact ⟨m,lm,by grind⟩
  · exact ⟨m,lm,by grind⟩
  exact ⟨m*p,Int.mul_pos lm (by omega),by grind⟩
end Local05
