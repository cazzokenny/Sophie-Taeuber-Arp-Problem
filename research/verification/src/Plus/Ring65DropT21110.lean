import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT21110 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s + s^2)
    (-a^2 - 2*a*s - 4*d*s + 2*s^2)
    (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)

theorem forceT21110 (u : Narrow04.Index k) (s a b c d : Int)
    (h : eqT21110 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT21110 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*a^2 =
          (-a^2 - 2*a*s - 4*d*s + 2*s^2)*(-1) +
          (s)*(-2*a - 4*d + 2*s) by grind]
    exact (Int.dvd_add (Int.dvd_mul_of_dvd_left h3)
        (Int.dvd_mul_of_dvd_left hs))
  have hb : (factor k:Int)∣b := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*b^2 =
          (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)*(-1) +
          (s)*(2*a - 2*b + 2*d + s) +
          (a)*(a - 2*b + 2*d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h4)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
  have hc : (factor k:Int)∣c := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*c^2 =
          (c^2 - 2*c*s + s^2)*(1) +
          (s)*(2*c - s) by grind]
    exact (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left hs))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*d^2 =
          (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(-1) +
          (s)*(2*b + 2*c + 2*d + 2*s) +
          (b)*(2*c + 2*d) +
          (c)*(-c - 2*d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hb))
        (Int.dvd_mul_of_dvd_left hc))
  exact ⟨hs,ha,hb,hc,hd⟩

theorem shrinkT21110 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT21110 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT21110 k s a b c d := by
  unfold eqT21110 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2))
      (t^2*(c^2 - 2*c*s + s^2))
      (t^2*(-a^2 - 2*a*s - 4*d*s + 2*s^2))
      (t^2*(a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (2*(t*b)*(t*c) + 2*(t*b)*(t*d) + 2*(t*b)*(t*s) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*c)^2 - 2*(t*c)*(t*s) + (t*s)^2)
      (-(t*a)^2 - 2*(t*a)*(t*s) - 4*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*a)^2 - 2*(t*a)*(t*b) + 2*(t*a)*(t*d) + 2*(t*a)*(t*s) - (t*b)^2 - 2*(t*b)*(t*s) + 2*(t*d)*(t*s) + (t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT21110 (u : Narrow04.Index k) :
    ¬run s k T2 ⟨true,true,true,false⟩ := by
  intro h
  change branchT2 s k ⟨true,true,true,false⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT21110 k) pos (forceT21110 u) (shrinkT21110 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT21110
  have cvt : quadraticT2 s k a b c d (sq (⟨true,true,true,false⟩ : Flags).p (b)) (sq (⟨true,true,true,false⟩ : Flags).q (d)) (sq (⟨true,true,true,false⟩ : Flags).r (a + d)) (sq (⟨true,true,true,false⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s + s^2)
    (-a^2 - 2*a*s - 4*d*s + 2*s^2)
    (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2) := by
    simp [quadraticT2,sq]
    apply Iff.of_eq
    congr 1 <;> grind
  rw [←cvt];exact t
#print axioms excludeT21110
end Ring65
