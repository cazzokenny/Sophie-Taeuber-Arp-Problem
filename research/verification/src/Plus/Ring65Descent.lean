import Plus.Ring65Divisibility
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

variable {A B C D₀ G t : Int} {m : Nat}

theorem strip (l : 0<t) (h : Fee (t*s) k m (t^2*A)) : Fee s k m A := by
  have nz : t^2≠0 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_ne_zero (by omega) (by omega)
  refine ⟨h.1,h.2.1,Int.eq_of_mul_eq_mul_left nz ?_⟩
  have := h.2.2;grind

theorem stripAll (l : 0<t)
    (h : Balance (t*s) k (t^2*G) (t^2*A) (t^2*B) (t^2*C) (t^2*D₀)) :
    Balance s k G A B C D₀ := by
  obtain ⟨i,j,l',m,n,r,u,a,b,c,d⟩ := h
  exact ⟨_,_,_,_,_,r,strip l u,strip l a,strip l b,strip l c,strip l d⟩

theorem reducedPower {x y : Int} (u : Narrow04.Index k) (n : Nat)
    (e : ¬(factor k:Int)∣y) (w : (factor k:Int)∣y*x^n) :
    (factor k:Int)∣x := by
  have h := (indexFactor u).1
  exact powerFactor h (Zig.remove h e w)

theorem descend (Q : Int → Int → Int → Int → Int → Prop) (r : 1<t)
    (cut : ∀s a b c d,Q s a b c d → t∣s ∧ t∣a ∧ t∣b ∧ t∣c ∧ t∣d)
    (step : ∀s a b c d,Q (t*s) (t*a) (t*b) (t*c) (t*d) → Q s a b c d)
    (l : 0<s) (h : Q s A B C D₀) : False := by
  have aux (n : Nat) : ∀s a b c d : Int,0<s → s≤n → Q s a b c d → False := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro x a b c d p z m
      obtain ⟨⟨y,rfl⟩,⟨a',rfl⟩,⟨b',rfl⟩,⟨c',rfl⟩,⟨d',rfl⟩⟩ := cut _ _ _ _ _ m
      have u : 0<y := by
        by_cases h : y≤0
        · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤t by omega) h;omega
        omega
      have w : y<t*y := by have := Int.mul_lt_mul_of_pos_right r u;omega
      exact ih _ _ _ _ _ u (by omega) (step _ _ _ _ _ m)
  exact aux s.toNat _ _ _ _ _ l (by omega) h

theorem Range.pos {a b c d : Int} (h : Range s j a b c d) : 0<s := by
  unfold Range at h;omega
#print axioms descend

end Ring65
