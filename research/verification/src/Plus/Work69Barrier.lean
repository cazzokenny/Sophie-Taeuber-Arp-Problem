import Plus.Work69Joined
import Plus.Work69Junction
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

/-- An inward directed cut with the marked tile on its left. -/
def Launch (s : Int) (p : Box) (v : V) (d : D) :=
  ¬Deep (hex s) v ∧ both (hex s) v d ∧ sideAt p v d

theorem Launch.inside (f : Launch s p v d) : Deep (hex s) (step v d) :=
  (limits f.2.1).2.2.resolve_left f.1

theorem Launch.spin (f : Launch s p v d) :
    Launch s (turn p) (Net45.spin v) (nxt d) := by
  refine ⟨?_,?_,(rotated p v d).1.mp f.2.2.1,fun h => f.2.2.2 ((rotated p v d).2.mpr h)⟩
  · intro h;apply f.1
    simp only [Deep,hex,Net45.spin,V.z] at h ⊢;omega
  simpa [hex,turn] using (spun _ _ _).mp f.2.1

def connects (s : Int) (p : Box) (x y : V) :=
  ∀F : V → Prop,(∀v d,Deep (hex s) v → Deep (hex s) (step v d) →
    ¬both p v d → F v → F (step v d)) → F x → F y

theorem outside (m : p∈ps) (h : Walk s ps x y) : connects s p x y := by
  intro F u
  induction h with
  | stay => exact id
  | unit a b t => exact u _ _ a b (fun k => t.2 ⟨_,m,k⟩)
  | join _ _ l r => exact fun t => r (l t)

theorem connects.spin (g : connects s p x y) :
    connects s (turn p) (Net45.spin x) (Net45.spin y) := by
  intro F f
  apply g (fun v => F (Net45.spin v))
  intro v d a b t
  have h : Net45.spin (step v d)=step (Net45.spin v) (nxt d) := by
    cases d <;> simp [step,Net45.spin,nxt] <;> omega
  have r := dspin b
  rw [h] at r ⊢
  exact f _ _ (dspin a) r (fun w => t ((spun p v d).mpr w))

theorem near (ok : p.ok) (l : p.c= -s) (r : p.f=s)
    (t : Deep (hex s) v) (u : Deep (hex s) (step v d)) (w : ¬both p v d)
    (f : p.b≤v.x) : p.b≤(step v d).x := by
  cases d <;> simp only [step,Deep,hex,V.z,Box.ok,both,Box.has,A,B,nxt,rev] at * <;> omega

theorem across (ok : p.ok) (l : p.c= -s) (r : p.d=s)
    (t : Deep (hex s) v) (u : Deep (hex s) (step v d)) (w : ¬both p v d)
    (f : p.b≤v.x ∨ p.f≤v.z) : p.b≤(step v d).x ∨ p.f≤(step v d).z := by
  cases d <;> simp only [step,Deep,hex,V.z,Box.ok,both,Box.has,A,B,nxt,rev] at * <;> omega

end Dual69
