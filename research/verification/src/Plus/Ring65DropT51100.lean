import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT51100 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-a^2 - 2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + s^2)
    (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)
    (2*a*d - 2*a*s - 2*c*d + 2*c*s + d^2 - 2*d*s + s^2)
    (a^2 + 4*a*s - d^2 + 2*d*s + 2*s^2)

theorem forceT51100 (u : Narrow04.Index k) (s a b c d : Int)
    (h : eqT51100 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT51100 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have hc : (factor k:Int)∣c := by
    apply reducedPower (y:=21) u 4 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 21*c^4 =
          (-a^2 - 2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + s^2)*(16*a^2 + 32*a*d + 16*c^2) +
          (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)*(32*a^2 + 32*a*b + 24*a*d + 16*b^2 - 32*b*c - 32*b*d + 37*c^2 - 2*c*d) +
          (2*a*d - 2*a*s - 2*c*d + 2*c*s + d^2 - 2*d*s + s^2)*(32*a^2 + 32*a*b + 16*a*c + 16*b^2 - 32*b*c - 32*b*d + 20*c^2) +
          (a^2 + 4*a*s - d^2 + 2*d*s + 2*s^2)*(16*a^2 + 32*a*b - 32*a*d + 16*b^2 - 32*b*c - 32*b*d) +
          (s)*(32*a^3 - 64*a^2*b + 64*a^2*c + 256*a^2*d - 144*a^2*s - 32*a*b^2 + 128*a*b*c + 128*a*b*d - 160*a*b*s + 40*a*c^2 + 64*a*c*d - 16*a*c*s + 48*a*d^2 - 16*a*d*s + 32*b^2*c + 32*b^2*d - 80*b^2*s - 64*b*c^2 - 128*b*c*d + 160*b*c*s - 64*b*d^2 + 160*b*d*s + 76*c^3 + 74*c^2*d - 110*c^2*s - 4*c*d^2 + 4*c*d*s) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left h2))
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=3) u 3 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 3*d^3 =
          (2*a*d - 2*a*s - 2*c*d + 2*c*s + d^2 - 2*d*s + s^2)*(2*a - d) +
          (a^2 + 4*a*s - d^2 + 2*d*s + 2*s^2)*(-4*d) +
          (s)*(4*a^2 - 4*a*c + 18*a*d - 2*a*s + 2*c*d + 6*d^2 + 9*d*s) +
          (c)*(4*a*d - 2*d^2) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h3)
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hc))
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*a^2 =
          (a^2 + 4*a*s - d^2 + 2*d*s + 2*s^2)*(1) +
          (s)*(-4*a - 2*d - 2*s) +
          (d)*(d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h4)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hd))
  have hb : (factor k:Int)∣b := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*b^2 =
          (-a^2 - 2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + s^2)*(-1) +
          (s)*(-2*a + 2*c + 2*d + s) +
          (c)*(2*b - c - 2*d) +
          (d)*(2*b - d) +
          (a)*(-a - 2*b) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hc))
        (Int.dvd_mul_of_dvd_left hd))
        (Int.dvd_mul_of_dvd_left ha))
  exact ⟨hs,ha,hb,hc,hd⟩

theorem shrinkT51100 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT51100 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT51100 k s a b c d := by
  unfold eqT51100 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(-a^2 - 2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + s^2))
      (t^2*(c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2))
      (t^2*(2*a*d - 2*a*s - 2*c*d + 2*c*s + d^2 - 2*d*s + s^2))
      (t^2*(a^2 + 4*a*s - d^2 + 2*d*s + 2*s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (-(t*a)^2 - 2*(t*a)*(t*b) - 2*(t*a)*(t*s) - (t*b)^2 + 2*(t*b)*(t*c) + 2*(t*b)*(t*d) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + (t*s)^2)
      ((t*c)^2 + 2*(t*c)*(t*d) - 4*(t*c)*(t*s) - 2*(t*d)*(t*s) + 2*(t*s)^2)
      (2*(t*a)*(t*d) - 2*(t*a)*(t*s) - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) + (t*d)^2 - 2*(t*d)*(t*s) + (t*s)^2)
      ((t*a)^2 + 4*(t*a)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + 2*(t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT51100 (u : Narrow04.Index k) :
    ¬run s k T5 ⟨true,true,false,false⟩ := by
  intro h
  change branchT5 s k ⟨true,true,false,false⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT51100 k) pos (forceT51100 u) (shrinkT51100 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT51100
  have cvt : quadraticT5 s k a b c d (sq (⟨true,true,false,false⟩ : Flags).p (a)) (sq (⟨true,true,false,false⟩ : Flags).q (c)) (sq (⟨true,true,false,false⟩ : Flags).r (a + d)) (sq (⟨true,true,false,false⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-a^2 - 2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + s^2)
    (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)
    (2*a*d - 2*a*s - 2*c*d + 2*c*s + d^2 - 2*d*s + s^2)
    (a^2 + 4*a*s - d^2 + 2*d*s + 2*s^2) := by
    simp [quadraticT5,sq]
    apply Iff.of_eq
    congr 1 <;> grind
  rw [←cvt];exact t
#print axioms excludeT51100
end Ring65
