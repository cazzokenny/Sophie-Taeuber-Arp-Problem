import Plus.Work69Barrier
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

structure Pair (s : Int) (p : Box) (v : V) (d : D) (w : V) (i : D) : Prop where
  ok : p.ok
  sub : Under p (hex s)
  first : Launch s p v d
  last : Launch s p w i
  there : connects s p (step v d) (step w i)
  back : connects s p (step w i) (step v d)

theorem Pair.swap (l : Pair s p v d w i) : Pair s p w i v d :=
  ⟨l.ok,l.sub,l.last,l.first,l.back,l.there⟩

theorem stepSpin (v : V) (d : D) : step (spin v) (nxt d)=spin (step v d) := by
  cases d <;> simp [step,nxt,spin] <;> omega

theorem Pair.rot (l : Pair s p v d w i) :
    Pair s (turn p) (spin v) (nxt d) (spin w) (nxt i) := by
  refine ⟨turnOk l.ok,?_,l.first.spin,l.last.spin,?_,?_⟩
  · simpa [turn,hex] using spinUnder l.sub
  · rw [stepSpin,stepSpin];exact l.there.spin
  rw [stepSpin,stepSpin];exact l.back.spin

theorem anchorBot (ok : p.ok) (u : Under p (hex s)) (f : Launch s p v d)
    (a : v.y= -s) :
    p.c= -s ∧ v.x=p.b ∧ (v.x=s → p.f=0) ∧
    (p.b≤(step v d).x ∨ p.f≤(step v d).z) ∧ (p.f=s → p.b≤(step v d).x) := by
  cases d <;> simp only [Launch,Deep,hex,Under,Box.ok,V.z,step,sideAt,both,Box.has,A,B,nxt,rev]
    at ok u f ⊢ <;> omega

theorem anchorRight (ok : p.ok) (u : Under p (hex s)) (f : Launch s p v d)
    (a : v.x=s) : p.b=s ∧ v.z=p.f := by
  cases d <;> simp only [Launch,Deep,hex,Under,Box.ok,V.z,sideAt,both,Box.has,A,B,nxt,rev]
    at ok u f ⊢ <;> omega

theorem nextCorner (u : Under p (hex s)) (f : Launch s p v d)
    (a : v.x+v.y=s) : p.f=s ∧ (step v d).x<p.b := by
  cases d <;> simp only [Launch,Deep,hex,Under,V.z,step,sideAt,both,Box.has,A,B,nxt,rev]
    at u f ⊢ <;> omega

theorem opposite (ok : p.ok) (u : Under p (hex s)) (f : Launch s p v d)
    (a : v.y=s) (l : p.c= -s) :
    p.d=s ∧ (step v d).x<p.b ∧ (step v d).z<p.f := by
  cases d <;> simp only [Launch,Deep,hex,Under,Box.ok,V.z,step,sideAt,both,Box.has,A,B,nxt,rev]
    at ok u f ⊢ <;> omega

end Dual69
