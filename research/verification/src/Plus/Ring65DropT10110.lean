import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT10110 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s + s^2)
    (a^2 + 2*a*d - 2*a*s - 2*d*s + s^2)
    (-a^2 - 2*a*b + 2*a*s - b^2 - 2*b*s + 2*s^2)

theorem forceT10110 (u : Narrow04.Index k) (s a b c d : Int)
    (h : eqT10110 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT10110 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have hc : (factor k:Int)∣c := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*c^2 =
          (c^2 - 2*c*s + s^2)*(1) +
          (s)*(2*c - s) by grind]
    exact (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left hs))
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=9) u 4 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 9*a^4 =
          (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(28*a^2 + 16*a*b) +
          (a^2 + 2*a*d - 2*a*s - 2*d*s + s^2)*(-7*a^2 - 32*a*b + 14*a*d - 16*b^2 + 8*b*d) +
          (-a^2 - 2*a*b + 2*a*s - b^2 - 2*b*s + 2*s^2)*(-16*a^2) +
          (s)*(18*a^3 - 152*a^2*b - 56*a^2*c - 42*a^2*d - 17*a^2*s - 64*a*b^2 - 32*a*b*c - 80*a*b*d + 28*a*d^2 - 14*a*d*s - 32*b^2*d + 16*b^2*s + 16*b*d^2 - 8*b*d*s) +
          (c)*(-56*a^2*b + 28*a^2*c + 56*a^2*d - 32*a*b^2 + 16*a*b*c + 32*a*b*d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hc))
  have hb : (factor k:Int)∣b := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*b^2 =
          (-a^2 - 2*a*b + 2*a*s - b^2 - 2*b*s + 2*s^2)*(-1) +
          (s)*(2*a - 2*b + 2*s) +
          (a)*(-a - 2*b) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h4)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*d^2 =
          (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(-1) +
          (s)*(2*b + 2*c + 2*d + 2*s) +
          (c)*(2*b - c - 2*d) +
          (b)*(2*d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hc))
        (Int.dvd_mul_of_dvd_left hb))
  exact ⟨hs,ha,hb,hc,hd⟩

theorem shrinkT10110 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT10110 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT10110 k s a b c d := by
  unfold eqT10110 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2))
      (t^2*(c^2 - 2*c*s + s^2))
      (t^2*(a^2 + 2*a*d - 2*a*s - 2*d*s + s^2))
      (t^2*(-a^2 - 2*a*b + 2*a*s - b^2 - 2*b*s + 2*s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (2*(t*b)*(t*c) + 2*(t*b)*(t*d) + 2*(t*b)*(t*s) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*c)^2 - 2*(t*c)*(t*s) + (t*s)^2)
      ((t*a)^2 + 2*(t*a)*(t*d) - 2*(t*a)*(t*s) - 2*(t*d)*(t*s) + (t*s)^2)
      (-(t*a)^2 - 2*(t*a)*(t*b) + 2*(t*a)*(t*s) - (t*b)^2 - 2*(t*b)*(t*s) + 2*(t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT10110 (u : Narrow04.Index k) :
    ¬run s k T1 ⟨false,true,true,false⟩ := by
  intro h
  change branchT1 s k ⟨false,true,true,false⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT10110 k) pos (forceT10110 u) (shrinkT10110 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT10110
  have cvt : quadraticT1 s k a b c d (sq (⟨false,true,true,false⟩ : Flags).p (a)) (sq (⟨false,true,true,false⟩ : Flags).q (b)) (sq (⟨false,true,true,false⟩ : Flags).r (d)) (sq (⟨false,true,true,false⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s + s^2)
    (a^2 + 2*a*d - 2*a*s - 2*d*s + s^2)
    (-a^2 - 2*a*b + 2*a*s - b^2 - 2*b*s + 2*s^2) := by
    simp [quadraticT1,sq]
    apply Iff.of_eq
    congr 1 <;> grind
  rw [←cvt];exact t
#print axioms excludeT10110
end Ring65
