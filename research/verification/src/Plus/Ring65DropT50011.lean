import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT50011 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d + 2*c*s + 2*d*s + s^2)
    (c^2 - 4*c*s - d^2 - 2*d*s + 2*s^2)
    (-a^2 - 2*a*s - c^2 - 2*c*d + 2*c*s - 2*d*s + s^2)
    (a^2 + 2*a*d + 4*a*s + 2*d*s + 2*s^2)

theorem forceT50011 (u : Narrow04.Index k) (s a b c d : Int)
    (h : eqT50011 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT50011 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=21) u 4 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 21*a^4 =
          (c^2 - 4*c*s - d^2 - 2*d*s + 2*s^2)*(-4*a^2 - 16*a*c) +
          (-a^2 - 2*a*s - c^2 - 2*c*d + 2*c*s - 2*d*s + s^2)*(-16*a^2 - 16*a*c + 8*a*d) +
          (a^2 + 2*a*d + 4*a*s + 2*d*s + 2*s^2)*(5*a^2 - 16*a*c - 2*a*d - 12*c^2) +
          (s)*(-52*a^3 + 48*a^2*c - 26*a^2*d + 14*a^2*s + 16*a*c^2 - 48*a*c*d + 80*a*c*s + 20*a*d^2 - 4*a*d*s + 24*c^2*d + 24*c^2*s) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
  have hc : (factor k:Int)∣c := by
    apply reducedPower (y:=3) u 3 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 3*c^3 =
          (c^2 - 4*c*s - d^2 - 2*d*s + 2*s^2)*(4*c) +
          (-a^2 - 2*a*s - c^2 - 2*c*d + 2*c*s - 2*d*s + s^2)*(c - 2*d) +
          (s)*(2*a*c - 4*a*d + 14*c^2 + 14*c*d - 9*c*s - 4*d^2 + 2*d*s) +
          (a)*(a*c - 2*a*d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*d^2 =
          (c^2 - 4*c*s - d^2 - 2*d*s + 2*s^2)*(-1) +
          (s)*(-4*c - 2*d + 2*s) +
          (c)*(c) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left hc))
  have hb : (factor k:Int)∣b := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*b^2 =
          (-2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d + 2*c*s + 2*d*s + s^2)*(-1) +
          (s)*(-2*a + 2*c + 2*d + s) +
          (a)*(-2*b) +
          (c)*(2*b) +
          (d)*(2*b) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
        (Int.dvd_mul_of_dvd_left hc))
        (Int.dvd_mul_of_dvd_left hd))
  exact ⟨hs,ha,hb,hc,hd⟩

theorem shrinkT50011 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT50011 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT50011 k s a b c d := by
  unfold eqT50011 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(-2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d + 2*c*s + 2*d*s + s^2))
      (t^2*(c^2 - 4*c*s - d^2 - 2*d*s + 2*s^2))
      (t^2*(-a^2 - 2*a*s - c^2 - 2*c*d + 2*c*s - 2*d*s + s^2))
      (t^2*(a^2 + 2*a*d + 4*a*s + 2*d*s + 2*s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (-2*(t*a)*(t*b) - 2*(t*a)*(t*s) - (t*b)^2 + 2*(t*b)*(t*c) + 2*(t*b)*(t*d) + 2*(t*c)*(t*s) + 2*(t*d)*(t*s) + (t*s)^2)
      ((t*c)^2 - 4*(t*c)*(t*s) - (t*d)^2 - 2*(t*d)*(t*s) + 2*(t*s)^2)
      (-(t*a)^2 - 2*(t*a)*(t*s) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - 2*(t*d)*(t*s) + (t*s)^2)
      ((t*a)^2 + 2*(t*a)*(t*d) + 4*(t*a)*(t*s) + 2*(t*d)*(t*s) + 2*(t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT50011 (u : Narrow04.Index k) :
    ¬run s k T5 ⟨false,false,true,true⟩ := by
  intro h
  change branchT5 s k ⟨false,false,true,true⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT50011 k) pos (forceT50011 u) (shrinkT50011 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT50011
  have cvt : quadraticT5 s k a b c d (sq (⟨false,false,true,true⟩ : Flags).p (a)) (sq (⟨false,false,true,true⟩ : Flags).q (c)) (sq (⟨false,false,true,true⟩ : Flags).r (a + d)) (sq (⟨false,false,true,true⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d + 2*c*s + 2*d*s + s^2)
    (c^2 - 4*c*s - d^2 - 2*d*s + 2*s^2)
    (-a^2 - 2*a*s - c^2 - 2*c*d + 2*c*s - 2*d*s + s^2)
    (a^2 + 2*a*d + 4*a*s + 2*d*s + 2*s^2) := by
    simp [quadraticT5,sq]
    apply Iff.of_eq
    congr 1 <;> grind
  rw [←cvt];exact t
#print axioms excludeT50011
end Ring65
