import Plus.Ring65Masks
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem gateE (o : Local F) (u : Wall F v E w)
    (a : LeftOK i) (b : RightOK j) (l : Beam F v i) (r : Beam F w j) (t : F x E) :
    Down v w i j (A x E) ↔ Down v w i j (B x E) := by
  have z := u.1
  have e : ¬(x.y=v.y ∧ v.x≤x.x ∧ x.x<w.x) := by
    intro h;apply u.2 _ _ _ t <;> cases x <;> cases v <;>
      simp only [ahead,toward,V.mk.injEq] at * <;> omega
  have m : i=W → ¬(x.y=v.y ∧ x.x<v.x) := by
    rintro rfl h
    apply l (step x E) _ (o.back _ _ t)
    cases x;cases v;simp only [step,ahead,toward,V.mk.injEq] at *;omega
  have n : j=E → ¬(x.y=w.y ∧ w.x≤x.x) := by
    rintro rfl h;apply r x _ t
    cases x;cases w;simp only [ahead,toward,V.mk.injEq] at *;omega
  simp only [Down,A,B,nxt,rev,toward,V.z,LeftOK,RightOK] at *
  grind

theorem wingPaid (g : Meter s k F) (a : Deep (hex s) v) (b : Deep (hex s) w)
    (u : Wall F v E w) (m : LeftOK i) (n : RightOK j) (l : Beam F v i) (r : Beam F w j) :
    Valid s k (wing s v w i j) := by
  have ok := wingOK (i:=i) (j:=j) a b u.1
  refine ⟨ok,byCuts g ok (wingProper a) (Down v w i j) (wingHas a b) ?_ ?_ ?_⟩
  · exact fun _ h => gateE g.loc u m n l r h
  · exact fun _ h => gateN g.loc u.1 l r h
  exact fun _ h => gateR u.1 l r h
#print axioms wingPaid

end Ring65
