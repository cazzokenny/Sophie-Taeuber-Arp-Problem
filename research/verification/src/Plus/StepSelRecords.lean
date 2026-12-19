import Plus.StepSelTranslate
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {R : Type} [CommRing R] {A B X Y : R} {m : Branch}
namespace Roots

theorem recordsUnique (s : Smooth A B) (k : m.valid A X) {w z : Roots A B X Y}
    (a : w.α m=z.α m) (b : w.β m=z.β m) : w=z := by
  obtain ⟨l,h⟩ := Branch.units k s
  rw [←(w.squares m).1] at l
  rw [←(w.squares m).2] at h
  have i := l.left
  have j := h.left
  have u := w.prod;have v := z.prod
  cases m <;> dsimp only [α,β] at a b i j
  · exact ext a b ((i.mul j).cancel (by rw [←a,←b] at v;grind))
  · exact ext (i.cancel (by grind)) b (j.cancel (by grind))
  exact ext a (j.cancel (by grind)) (i.cancel (by grind))

theorem recordsExist (s : Smooth A B) (k : m.valid A X) (h : On A B X Y)
    (zero : X=0 ∨ X+A=0 → Y=0) {a b : R} (p : a*a=m.a A B X) (q : b*b=m.b A B X) :
    ∃ w : Roots A B X Y,w.α m=a ∧ w.β m=b := by
  obtain ⟨l,r⟩ := Branch.units k s
  rw [←p] at l;rw [←q] at r
  have u := l.left;have v := r.left
  cases m <;> dsimp only [Branch.a,Branch.b,Branch.valid] at p q k
  · obtain ⟨c,t⟩ := (u.mul v).solve Y
    have f : c*c=X+B := by
      apply (l.mul r).cancel
      calc
        _ = (a*b*c)*(a*b*c) := by grind
        _ = _ := by rw [t,p,q];exact h
    exact ⟨⟨a,b,c,p,q,f,t⟩,rfl,rfl⟩
  · have := zero (.inl k)
    obtain ⟨c,t⟩ := v.solve a
    have f : c*c=X+B := by
      apply r.cancel
      calc
        _ = (b*c)*(b*c) := by grind
        _ = _ := by rw [t,p,q]
    exact ⟨⟨0,b,c,by grind,q,f,by grind⟩,t,rfl⟩
  have := zero (.inr k)
  obtain ⟨c,t⟩ := u.solve b
  have f : c*c=X+B := by
    apply l.cancel
    calc
      _ = (a*c)*(a*c) := by grind
      _ = _ := by rw [t,p,q]
  exact ⟨⟨a,0,c,p,by grind,f,by grind⟩,rfl,t⟩

end Roots
end Sel05
