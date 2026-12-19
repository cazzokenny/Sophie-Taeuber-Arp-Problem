import Plus.Ring65Descent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def eqT41110 (k : Nat) (s a b c d : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)
    (-a^2 - 2*a*s - 2*c*d + 2*c*s - 2*d*s + s^2)
    (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)

theorem forceT41110 (u : Narrow04.Index k) (o : k≠13) (s a b c d : Int)
    (h : eqT41110 k s a b c d) :
    (factor k:Int)∣s ∧ (factor k:Int)∣a ∧ (factor k:Int)∣b ∧ (factor k:Int)∣c ∧ (factor k:Int)∣d := by
  unfold eqT41110 at h
  obtain ⟨hs,h1,h2,h3,h4⟩ := allDvd u h
  have ha : (factor k:Int)∣a := by
    apply reducedPower (y:=117) u 5 (by rcases u with rfl|rfl|rfl|rfl <;> first | decide | contradiction)
    rw [show 117*a^5 =
          (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)*(320*a^2*c - 1104*a*b*c - 788*a*c^2 - 512*b^2*c - 128*b*c^2) +
          (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)*(-197*a^3 - 672*a^2*b + 320*a^2*c + 2208*a*b^2 + 472*a*b*c - 1576*a*b*d - 788*a*c^2 - 394*a*c*d + 1024*b^3 - 256*b^2*c - 256*b^2*d - 128*b*c^2 - 64*b*c*d) +
          (-a^2 - 2*a*s - 2*c*d + 2*c*s - 2*d*s + s^2)*(-197*a^3 - 352*a^2*b - 160*a^2*d + 1104*a*b^2 - 1024*a*b*d - 197*a*c^2 + 512*b^3 - 32*b*c^2) +
          (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)*(-80*a^3 - 512*a^2*b) +
          (s)*(-234*a^4 + 160*a^3*b - 394*a^3*c - 948*a^3*d + 671*a^3*s + 1184*a^2*b^2 - 2624*a^2*b*c - 3072*a^2*b*d + 2208*a^2*b*s + 246*a^2*c^2 + 320*a^2*c*d - 1280*a^2*c*s - 320*a^2*d^2 + 160*a^2*d*s + 1024*a*b^3 + 8832*a*b^2*c + 6624*a*b^2*d - 5520*a*b^2*s + 5608*a*b*c^2 - 1104*a*b*c*d + 1264*a*b*c*s - 5200*a*b*d^2 + 4176*a*b*d*s - 1182*a*c^3 - 1970*a*c^2*d + 3349*a*c^2*s - 788*a*c*d^2 + 788*a*c*d*s + 4096*b^3*c + 3072*b^3*d - 2560*b^3*s + 256*b^2*c^2 - 512*b^2*c*d + 1536*b^2*c*s - 512*b^2*d^2 + 512*b^2*d*s - 192*b*c^3 - 320*b*c^2*d + 544*b*c^2*s - 128*b*c*d^2 + 128*b*c*d*s) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
        (Int.dvd_mul_of_dvd_left h2))
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left h4))
        (Int.dvd_mul_of_dvd_left hs))
  have hb : (factor k:Int)∣b := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> first | decide | contradiction)
    rw [show 1*b^2 =
          (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)*(-1) +
          (s)*(2*a - 2*b + 2*d + s) +
          (a)*(a - 2*b + 2*d) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h4)
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
  have hc : (factor k:Int)∣c := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> first | decide | contradiction)
    rw [show 1*c^2 =
          (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)*(1) +
          (-a^2 - 2*a*s - 2*c*d + 2*c*s - 2*d*s + s^2)*(1) +
          (s)*(2*a + 2*c + 4*d - 3*s) +
          (a)*(a) by grind]
    exact (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h2)
        (Int.dvd_mul_of_dvd_left h3))
        (Int.dvd_mul_of_dvd_left hs))
        (Int.dvd_mul_of_dvd_left ha))
  have hd : (factor k:Int)∣d := by
    apply reducedPower (y:=1) u 2 (by rcases u with rfl|rfl|rfl|rfl <;> first | decide | contradiction)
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

theorem shrinkT41110 {t : Int} (l : 0<t) (s a b c d : Int)
    (g : eqT41110 k (t*s) (t*a) (t*b) (t*c) (t*d)) : eqT41110 k s a b c d := by
  unfold eqT41110 at *
  apply stripAll l
  have w : Balance (t*s) k
      (t^2*(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2))
      (t^2*(2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2))
      (t^2*(c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2))
      (t^2*(-a^2 - 2*a*s - 2*c*d + 2*c*s - 2*d*s + s^2))
      (t^2*(a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2)) =
    Balance (t*s) k
      (2*(t*a)*(t*b) - 2*(t*a)*(t*d) + (t*b)^2 - 2*(t*b)*(t*c) - 2*(t*b)*(t*d) + 2*(t*c)*(t*d) + (t*d)^2)
      (2*(t*b)*(t*c) + 2*(t*b)*(t*d) + 2*(t*b)*(t*s) - (t*c)^2 - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - (t*d)^2 + 2*(t*d)*(t*s) + 2*(t*s)^2)
      ((t*c)^2 + 2*(t*c)*(t*d) - 4*(t*c)*(t*s) - 2*(t*d)*(t*s) + 2*(t*s)^2)
      (-(t*a)^2 - 2*(t*a)*(t*s) - 2*(t*c)*(t*d) + 2*(t*c)*(t*s) - 2*(t*d)*(t*s) + (t*s)^2)
      ((t*a)^2 - 2*(t*a)*(t*b) + 2*(t*a)*(t*d) + 2*(t*a)*(t*s) - (t*b)^2 - 2*(t*b)*(t*s) + 2*(t*d)*(t*s) + (t*s)^2) := by
    congr 1 <;> grind
  rw [w];exact g

theorem excludeT41110 (u : Narrow04.Index k) (o : k≠13) :
    ¬run s k T4 ⟨true,true,true,false⟩ := by
  intro h
  change branchT4 s k ⟨true,true,true,false⟩ at h
  obtain ⟨a,b,c,d,r,_,t⟩ := h
  have pos : 1<(factor k:Int) := by have := (indexFactor u).1.1;omega
  apply descend (eqT41110 k) pos (forceT41110 u o) (shrinkT41110 (by omega)) r.pos (A:=a) (B:=b) (C:=c) (D₀:=d)
  unfold eqT41110
  have cvt : quadraticT4 s k a b c d (sq (⟨true,true,true,false⟩ : Flags).p (b)) (sq (⟨true,true,true,false⟩ : Flags).q (c)) (sq (⟨true,true,true,false⟩ : Flags).r (a + d)) (sq (⟨true,true,true,false⟩ : Flags).t (c + d)) =
    Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + 2*s^2)
    (c^2 + 2*c*d - 4*c*s - 2*d*s + 2*s^2)
    (-a^2 - 2*a*s - 2*c*d + 2*c*s - 2*d*s + s^2)
    (a^2 - 2*a*b + 2*a*d + 2*a*s - b^2 - 2*b*s + 2*d*s + s^2) := by
    simp [quadraticT4,sq]
    apply Iff.of_eq
    congr 1 <;> grind
  rw [←cvt];exact t
#print axioms excludeT41110
end Ring65
