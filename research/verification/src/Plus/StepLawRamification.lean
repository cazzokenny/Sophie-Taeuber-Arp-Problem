import Plus.StepLawMatch
import Plus.StepLawCharts
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1700000
variable {p : Nat} {a b c i j x y z : Int}

theorem cancelSq (lp : 11≤p) (h : a∈classes) (m n : Nat) :
    ¬(p:Int)^2∣attach a m n p := by
  have u := classUnit lp h
  unfold attach
  split
  · rintro ⟨k,t⟩
    exact u ⟨k,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)⟩
  exact fun v => u (Int.dvd_trans (baseDiv (by decide : 0<2)) v)

theorem atLeast {t : Ticket} (h : t∈deck) :
    (2∣t.a ∨ 2∣t.b ∨ 2∣t.c) ∧ (3∣t.a ∨ 3∣t.b ∨ 3∣t.c) := by
  have u : ∀ s ∈ deck, (2∣s.a ∨ 2∣s.b ∨ 2∣s.c) ∧ (3∣s.a ∨ 3∣s.b ∨ 3∣s.c) := by
    decide +kernel
  exact u _ h

theorem pushed {q : Int} (h : q∣a) (m n p : Nat) : q∣attach a m n p := by
  unfold attach;split
  · exact Int.dvd_mul_of_dvd_left h
  exact h

theorem badPrime (lp : 11≤p) {t : Ticket} (h : t∈deck) :
    Branch p (t.d p) (t.e p) (t.f p) := by
  have ⟨u,v,w,k⟩ := shape h
  refine ⟨?_,cancelSq lp u _ _,cancelSq lp v _ _,cancelSq lp w _ _⟩
  rcases (show t.slot=0 ∨ t.slot=1 ∨ t.slot=2 ∨ t.slot=3 by omega) with e|e|e|e
  · left;simp [Ticket.d,attach,e]
  · right;left;simp [Ticket.e,attach,e]
  · right;right;simp [Ticket.f,attach,e]
  left;simp [Ticket.d,attach,e]

theorem vanishes (u : (p:Int)∣a) (t : (p:Int)∣x-a*y^2) : (p:Int)∣x :=
  Zig.viaD (Int.dvd_add t (Int.dvd_mul_of_dvd_left (c:=y^2) u)) (by grind)

theorem timesPrime (p : Nat) (a : Int) : (p:Int)∣a*p := Int.dvd_mul_left _ _

theorem unscale (lp : 11≤p) (k : (p:Int)^2∣(a*p)*x^2+i*((p:Int)*z)^2-(b*p)*y^2) :
    (p:Int)∣a*x^2-b*y^2 := by
  obtain ⟨l,h⟩ := k
  exact ⟨l-i*z^2,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by grind)⟩
end Local05
