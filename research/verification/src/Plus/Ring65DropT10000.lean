import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT10000 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s - d^2 + s^2)
    (a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s + s^2)
    (-a^2 - 2*a*b + 2*a*s - 2*b*s + 2*s^2)

theorem forceT10000 (u : Narrow04.Index k) (s a b c d : Int)
    (h : eqT10000 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT10000 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=81) u 5 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 81*a^5 =
          (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(-256*a^3 - 256*a^2*b - 256*a^2*c + 128*a^2*d - 16*a*b^2 - 32*a*b*c - 32*a*b*d + 96*a*c^2 - 96*a*c*d) +
          (c^2 - 2*c*s - d^2 + s^2)*(-256*a^3 + 256*a^2*b - 256*a^2*c - 384*a^2*d + 144*a*b^2 - 224*a*b*c - 96*a*b*d + 96*a*c^2 + 96*a*c*d) +
          (a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s + s^2)*(-256*a^2*c - 256*a^2*d + 192*a*b^2 - 128*a*b*c - 128*a*b*d) +
          (-a^2 - 2*a*b + 2*a*s - 2*b*s + 2*s^2)*(-81*a^3 + 162*a^2*b - 256*a^2*c - 256*a^2*d + 124*a*b^2 - 128*a*b*c - 128*a*b*d + 8*b^3) +
          (s)*(162*a^4 + 26*a^3*b + 512*a^3*d + 930*a^3*s + 972*a^2*b^2 + 1024*a^2*b*c - 256*a^2*b*d - 68*a^2*b*s - 1024*a^2*c*d + 1536*a^2*c*s - 768*a^2*d^2 + 896*a^2*d*s + 264*a*b^3 + 128*a*b^2*c + 224*a*b^2*d - 552*a*b^2*s - 576*a*b*c^2 - 128*a*b*c*d + 672*a*b*c*s - 192*a*b*d^2 + 544*a*b*d*s + 192*a*c^2*d - 288*a*c^2*s + 192*a*c*d^2 + 96*a*c*d*s + 16*b^4 - 16*b^3*s) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left h2))
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> decide)
    rw [show 1*d^2 =
          (a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s + s^2)*(1) +
          (s)*(2*a + 2*d - s) +
          (a)*(-a - 2*d) by grind]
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

theorem shrinkT10000 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT10000 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT10000 k s a b c d := by
  unfold eqT10000 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2))
      (t^2*(c^2 - 2*c*s - d^2 + s^2))
      (t^2*(a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s + s^2))
      (t^2*(-a^2 - 2*a*b + 2*a*s - 2*b*s + 2*s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (-(t*b)^2 + 2*(t*b)*(t*c) + 2*(t*b)*(t*d) + 2*(t*b)*(t*s) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*c)^2 - 2*(t*c)*(t*s) - (t*d)^2 + (t*s)^2)
      ((t*a)^2 + 2*(t*a)*(t*d) - 2*(t*a)*(t*s) + (t*d)^2 - 2*(t*d)*(t*s) + (t*s)^2)
      (-(t*a)^2 - 2*(t*a)*(t*b) + 2*(t*a)*(t*s) - 2*(t*b)*(t*s) + 2*(t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT10000 (u : Narrow04.Index k) :
    ¬run s k T1 ⟨false,false,false,false⟩ := by
  intro h
  change branchT1 s k ⟨false,false,false,false⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT10000 k) pos (forceT10000 u) (shrinkT10000 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT10000
  have cvt : quadraticT1 s k a b c d (sq (⟨false,false,false,false⟩ : Flags).p (a)) (sq (⟨false,false,false,false⟩ : Flags).q (b)) (sq (⟨false,false,false,false⟩ : Flags).r (d)) (sq (⟨false,false,false,false⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 - 2*c*s - d^2 + s^2)
    (a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s + s^2)
    (-a^2 - 2*a*b + 2*a*s - 2*b*s + 2*s^2) := by
    simp [quadraticT1,sq]
  rw [←cvt];exact t
#print axioms excludeT10000
end Ring65
