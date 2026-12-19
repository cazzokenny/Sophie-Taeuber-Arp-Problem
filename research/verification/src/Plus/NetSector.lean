import Plus.NetReverse
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

theorem backwardsShut (o : Local F) (u : ∀x,F x d → (q.has (A x d) ↔ q.has (B x d)))
    (h : F v (rev d)) (k : q.has (A v (rev d))) : q.has (B v (rev d)) := by
  have i := o.back _ _ h
  have j := atOther v (rev d)
  rw [flipDir] at i j
  have w := u _ i;rw [j.1,j.2] at w;exact w.mpr k
theorem byCuts (g : Meter s k F) (u : q.ok) (n : q≠hex s)
    (T : Cell → Prop) (r : ∀t,q.has t ↔ (hex s).has t ∧ T t)
    (h : ∀v,F v E → (T (A v E) ↔ T (B v E)))
    (i : ∀v,F v N → (T (A v N) ↔ T (B v N)))
    (l : ∀v,F v R → (T (A v R) ↔ T (B v R))) : Price s k q := by
  apply g.read _ u n (Junction.coordinates u (fun t a => ((r t).mp a).1))
  have m (d : D) (j : ∀v,F v d → (T (A v d) ↔ T (B v d))) (v : V) (t : F v d) :
      q.has (A v d) ↔ q.has (B v d) := by
    rw [r,r];simp only [(g.cap _ _ t).1,(g.cap _ _ t).2,true_and];exact j _ t
  intro v d t
  cases d with
  | E => exact (m _ h v t).mp
  | N => exact (m _ i v t).mp
  | R => exact (m _ l v t).mp
  | W => exact backwardsShut g.loc (m _ h) t
  | S => exact backwardsShut g.loc (m _ i) t
  | L => exact backwardsShut g.loc (m _ l) t

theorem leftDown (o : Local F) (u : Beam F ⟨a,b⟩ S) (h : F v N) :
    ¬(v.x=a ∧ v.y<b) := by
  intro e;apply u (step v N) _ (o.back _ _ h)
  simp only [step,ahead,toward,V.mk.injEq];omega
theorem leftUp (o : Local F) (u : Beam F ⟨a,b⟩ L) (h : F v R) :
    ¬(v.z=a+b ∧ v.x<a) := by
  intro e;apply u (step v R) _ (o.back _ _ h)
  simp only [step,ahead,toward,V.mk.injEq,V.z] at *;omega
theorem sideRight (u : Beam F ⟨e,b⟩ R) (h : F v R) : ¬(v.z=b+e ∧ e≤v.x) := by
  intro r;apply u v _ h
  cases v;simp only [ahead,toward,V.mk.injEq,V.z] at *;omega
theorem connecting (u : Wall F ⟨a,b⟩ E ⟨e,b⟩) (h : F v E) :
    ¬(v.y=b ∧ a≤v.x ∧ v.x<e) := by
  intro t;apply u.2 v _ _ h <;> cases v <;> simp only [ahead,toward,V.mk.injEq] at * <;> omega

theorem tipPaid (g : Meter s k F) (u : Junction.inside s a b)
    (l : Beam F ⟨a,b⟩ L) (h : Beam F ⟨a,b⟩ S) :
    Price s k (Trident.tipBox s a b) := by
  apply byCuts g _ _ (fun t => t.x<a ∧ t.z<a+b) (Trident.tipHas u)
  · intro v _;rfl
  · intro v f;have := leftDown g.loc h f;simp only [A,B,rev,nxt];omega
  · intro v f;have := leftUp g.loc l f;simp only [A,B,rev,nxt,V.z] at *;omega
  · simp only [Box.ok,Trident.tipBox,yC,V.z,Junction.inside] at *;omega
  intro e;have := congrArg Box.b e;simp only [Trident.tipBox,yC,hex,Junction.inside] at *;omega

theorem midPaid (g : Meter s k F) (u : Junction.inside s a b) (v : Junction.inside s e b)
    (h : Beam F ⟨a,b⟩ S) (l : Beam F ⟨e,b⟩ R) (w : Wall F ⟨a,b⟩ E ⟨e,b⟩) :
    Price s k (Trident.midBox s a b e) := by
  have t : a<e := w.1.2
  apply byCuts g _ _ (fun q => a≤q.x ∧ q.y<b ∧ q.z<b+e) (Trident.midHas u v)
  · intro x f;have := connecting w f;simp only [A,B,rev,nxt];omega
  · intro x f;have := leftDown g.loc h f;simp only [A,B,rev,nxt];omega
  · intro x f;have := sideRight l f;simp only [A,B,rev,nxt,V.z] at *;omega
  · simp only [Box.ok,Trident.midBox,Junction.inside] at *;omega
  intro y;have := congrArg Box.a y;simp only [Trident.midBox,hex,Junction.inside] at *;omega

end Net45
