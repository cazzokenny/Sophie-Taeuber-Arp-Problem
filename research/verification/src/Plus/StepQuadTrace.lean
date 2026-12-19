import Plus.StepQuadWindow
open Poly HalfNet
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

theorem boxAdvance (a : Start P v d) (g : Inside P p) {i : Int} (l : 0<i)
    (h : both p (travel v d i) d) : Deep P (travel v d i) ∧ toward v d (travel v d i) := by
  cases d <;> simp only [Deep,Inside,Start,toward,both,A,B,nxt,rev,Box.has,travel,V.z] at * <;> (try simp) <;> omega

theorem boxEntry (b : Web P ps) (a : Deep P w) (hp : p∈ps)
    (e : both p w d) (r : ray ps w (rev d)) : joint ps w := by
  obtain ⟨u,g⟩ := beginAt a (rev d)
  obtain ⟨q,l,x⟩ := b.cover _ u
  obtain ⟨t,m,y⟩ := b.cover _ g
  refine ⟨p,q,t,⟨hp,atEnd _ e.1⟩,⟨l,atEnd _ x⟩,⟨m,atEnd _ y⟩,?_,?_,?_⟩
  · intro z;subst q;exact r _ hp (back e (.inl x))
  · intro z;subst t;exact r _ hp (back e (.inr y))
  intro z;subst t;exact r _ l ⟨x,y⟩
theorem boxCarry (b : Web P ps) (a : Start P v d) (r : ray ps v d)
    {i : Nat} (hp : p∈ps) (e : both p (travel v d i) d) :
    ∃ w, toward v d w ∧ Place P ps w := by
  induction i generalizing p with
  | zero =>
    have u : travel v d (0:Nat) = v := by cases d <;> simp [travel]
    rw [u] at e
    exact False.elim (r _ hp e)
  | succ i ih =>
    let w := travel v d (i+1:Nat)
    obtain ⟨l,f⟩ := boxAdvance a (b.inside _ hp) (by omega) e
    by_cases g : ray ps w (rev d)
    · exact ⟨w,f,l,boxEntry b l hp e g⟩
    obtain ⟨q,y,z⟩ := notRay g
    apply ih y
    unfold w at z
    have := along.mp z
    rwa [show ((i+1:Nat):Int)-1=i by omega] at this

theorem boxLaunch (b : Web P ps) (a : Start P v d) (r : ray ps v d) :
    runs ps v d ∨ ∃ w, toward v d w ∧ Place P ps w := by
  by_cases h : ∃ w, toward v d w ∧ Place P ps w
  · exact .inr h
  left;intro p y
  by_cases k : stopAt v d p
  · exact k
  obtain ⟨u,e⟩ := witness (b.ok _ y) k
  have g := boxCarry (i:=(delay p v d).toNat) b a r y
  rw [Int.toNat_of_nonneg u] at g
  exact False.elim (h (g e))

theorem reaches (b : Web P ps) (a : Deep P v) (r : ray ps v d) :
    runs ps v d ∨ ∃ w, toward v d w ∧ Place P ps w :=
  boxLaunch b (beginAt a d) r

end Quad05
