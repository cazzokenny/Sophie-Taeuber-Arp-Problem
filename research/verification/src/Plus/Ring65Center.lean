import Plus.Ring65Wing
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

structure Inside (s : Int) (v w x y : V) (j : D) : Prop where
  a : Deep (hex s) v
  b : Deep (hex s) w
  c : Deep (hex s) x
  z : Deep (hex s) y
  ab : toward v E w
  bc : toward w j x
  cz : toward x W y
  za : toward y S v
  kind : j=N ∨ j=L

theorem Shell.inside (a : Shell s k F v w x y E j W S r₁ r₂ r₃ r₄)
    (o : j=N ∨ j=L) : Inside s v w x y j :=
  ⟨a.a,a.b,a.c,a.z,a.ab.1,a.bc.1,a.cz.1,a.za.1,o⟩

def center (v w x : V) : Box := ⟨v.x,w.x,v.y,x.y,v.z,x.z⟩

theorem Inside.valid (a : Inside s v w x y j) :
    (center v w x).ok ∧ center v w x ≠ hex s ∧ Under (center v w x) (hex s) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl|rfl⟩ := a <;>
    simp only [center,hex,Box.ok,Under,Deep,ne_eq,Box.mk.injEq,toward,V.z] at * <;> omega

theorem eAvoid (h : Wall F v E w) (t : F u E) :
    ¬(u.y=v.y ∧ v.x≤u.x ∧ u.x<w.x) := by
  have z := h.1
  intro b;apply h.2 _ _ _ t <;> cases u <;> cases v <;>
    simp only [ahead,toward,V.mk.injEq] at * <;> omega

theorem nAvoid (h : Wall F v N w) (t : F u N) :
    ¬(u.x=v.x ∧ v.y≤u.y ∧ u.y<w.y) := by
  have z := h.1
  intro b;apply h.2 _ _ _ t <;> cases u <;> cases v <;>
    simp only [ahead,toward,V.mk.injEq] at * <;> omega

theorem rAvoid (h : Wall F v R w) (t : F u R) :
    ¬(u.z=v.z ∧ v.x≤u.x ∧ u.x<w.x) := by
  have z := h.1
  intro b;apply h.2 _ _ _ t <;> cases u <;> cases v <;>
    simp only [ahead,toward,V.mk.injEq,V.z] at * <;> omega

theorem Shell.centerPaid (a : Shell s k F v w x y E j W S r₁ r₂ r₃ r₄)
    (o : j=N ∨ j=L) : Valid s k (center v w x) := by
  have b := a.inside o
  obtain ⟨k,n,r⟩ := b.valid
  obtain ⟨_,_,_,_,e,h,l,p,_⟩ := b
  have m := a.meter.loc
  refine ⟨k,byCuts a.meter k n (center v w x).has ?_ ?_ ?_ ?_⟩
  · intro t;exact ⟨fun z => ⟨below r z,z⟩,And.right⟩
  · intro u t
    have f := eAvoid a.ab t
    have := eAvoid (a.cz.back m) t
    simp only [toward,center,A,B,nxt,rev,Box.has,V.z] at e h l p f this ⊢
    omega
  · intro u t
    have f := nAvoid (a.za.back m) t
    rcases o with rfl|rfl
    · have z := nAvoid a.bc t
      simp only [toward,center,A,B,nxt,rev,Box.has,V.z] at e h l p f z ⊢;omega
    simp only [toward,center,A,B,nxt,rev,Box.has,V.z] at e h l p f ⊢;omega
  intro u t
  rcases o with rfl|rfl
  · simp only [toward,center,A,B,nxt,rev,Box.has,V.z] at e h l p ⊢;omega
  have z := rAvoid (a.bc.back m) t
  simp only [toward,center,A,B,nxt,rev,Box.has,V.z] at e h l p z ⊢;omega
#print axioms Shell.centerPaid

end Ring65
