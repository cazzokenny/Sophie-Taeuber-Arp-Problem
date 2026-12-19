import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT20010 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s - d^2 + s^2)
    (-a^2 - 2*a*s + d^2 - 4*d*s + 2*s^2)
    (a^2 - 2*a*b + 2*a*d + 2*a*s - 2*b*s + 2*d*s + s^2)

theorem forceT20010 (u : Narrow04.Index k) (s a b c d : Int)
    (h : eqT20010 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT20010 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=9) u 4 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 9*a^4 =
          (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(-16*a^2 - 8*a*b - 16*a*c + 8*a*d) +
          (c^2 - 2*c*s - d^2 + s^2)*(-16*a^2 + 24*a*b - 16*a*c - 24*a*d) +
          (-a^2 - 2*a*s + d^2 - 4*d*s + 2*s^2)*(-12*a^2 + 16*a*b - 16*a*c - 16*a*d) +
          (a^2 - 2*a*b + 2*a*d + 2*a*s - 2*b*s + 2*d*s + s^2)*(-3*a^2 + 10*a*b - 16*a*c - 10*a*d + 4*b^2 - 8*b*d) +
          (s)*(-18*a^3 + 38*a^2*b - 22*a^2*d + 75*a^2*s + 28*a*b^2 + 64*a*b*c + 40*a*b*d - 50*a*b*s - 64*a*c*d + 96*a*c*s - 60*a*d^2 + 50*a*d*s + 8*b^3 - 24*b^2*d - 4*b^2*s + 16*b*d^2 + 8*b*d*s) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left h2))
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*d^2 =
          (-a^2 - 2*a*s + d^2 - 4*d*s + 2*s^2)*(1) +
          (s)*(2*a + 4*d - 2*s) +
          (a)*(a) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h3)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
  have hc : (factor k:Int)∣c := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*c^2 =
          (c^2 - 2*c*s - d^2 + s^2)*(1) +
          (s)*(2*c - s) +
          (d)*(d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hd))
  have hb : (factor k:Int)∣b := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*b^2 =
          (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(-1) +
          (s)*(2*b + 2*c + 2*d + 2*s) +
          (d)*(2*b - 2*c - d) +
          (c)*(2*b - c) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hd))
        (Int.dvd_mul_of_dvd_left hc))
  exact ⟨hs,ha,hb,hc,hd⟩

theorem shrinkT20010 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT20010 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT20010 k s a b c d := by
  unfold eqT20010 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2))
      (t^2*(c^2 - 2*c*s - d^2 + s^2))
      (t^2*(-a^2 - 2*a*s + d^2 - 4*d*s + 2*s^2))
      (t^2*(a^2 - 2*a*b + 2*a*d + 2*a*s - 2*b*s + 2*d*s + s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (-(t*b)^2 + 2*(t*b)*(t*c) + 2*(t*b)*(t*d) + 2*(t*b)*(t*s) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*c)^2 - 2*(t*c)*(t*s) - (t*d)^2 + (t*s)^2)
      (-(t*a)^2 - 2*(t*a)*(t*s) + (t*d)^2 - 4*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*a)^2 - 2*(t*a)*(t*b) + 2*(t*a)*(t*d) + 2*(t*a)*(t*s) - 2*(t*b)*(t*s) + 2*(t*d)*(t*s) + (t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT20010 (u : Narrow04.Index k) :
    ¬run s k T2 ⟨false,false,true,false⟩ := by
  intro h
  change branchT2 s k ⟨false,false,true,false⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT20010 k) pos (forceT20010 u) (shrinkT20010 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT20010
  have cvt : quadraticT2 s k a b c d (sq (⟨false,false,true,false⟩ : Flags).p (b)) (sq (⟨false,false,true,false⟩ : Flags).q (d)) (sq (⟨false,false,true,false⟩ : Flags).r (a + d)) (sq (⟨false,false,true,false⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s - d^2 + s^2)
    (-a^2 - 2*a*s + d^2 - 4*d*s + 2*s^2)
    (a^2 - 2*a*b + 2*a*d + 2*a*s - 2*b*s + 2*d*s + s^2) := by
    simp [quadraticT2,sq]
    apply Iff.of_eq
    congr 1 <;> grind
  rw [←cvt];exact t
#print axioms excludeT20010
end Ring65
