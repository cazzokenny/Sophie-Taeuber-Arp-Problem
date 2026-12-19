import Plus.Work69Bulk
import Plus.Ring65System
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Ring65
open Floor69 (Bulk Heavy)
namespace Crown69
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem shutCenter (a : Shell s k F v w x y E j W S r₁ r₂ r₃ r₄)
    (o : j=N ∨ j=L) : Shut F (center v w x) := by
  have b := a.inside o
  obtain ⟨k,n,r⟩ := b.valid
  obtain ⟨_,_,_,_,e,h,l,p,_⟩ := b
  have m := a.meter.loc
  refine Floor69.closedBy a.meter (center v w x).has ?_ ?_ ?_ ?_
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

theorem shutWing (g : Meter s k F) (a : Deep (hex s) v) (b : Deep (hex s) w)
    (u : Wall F v E w) (m : LeftOK i) (n : RightOK j) (l : Beam F v i) (r : Beam F w j) :
    Shut F (wing s v w i j) := by
  refine Floor69.closedBy g (Down v w i j) (wingHas a b) ?_ ?_ ?_
  · exact fun _ h => gateE g.loc u m n l r h
  · exact fun _ h => gateN g.loc u.1 l r h
  exact fun _ h => gateR u.1 l r h

theorem shutPort (n : Nat) (g : Meter s k F) (a : Deep (hex s) v)
    (b : Deep (hex s) w) (u : Wall F v d w) (l : Beam F v i) (r : Beam F w j)
    (e : wind nxt n d=E) (m : LeftOK (wind nxt n i)) (q : RightOK (wind nxt n j)) :
    Shut F (mouth s v w n i j) := by
  induction n generalizing F v w d i j with
  | zero =>
    change d=E at e;subst d
    exact shutWing g a b u m q l r
  | succ n ih =>
    exact undoShut (ih g.rot (dspin a) (dspin b) u.rot l.rot r.rot e m q)

theorem shutRegion (g : Meter s k F) (a : Deep (hex s) v) (b : Deep (hex s) w)
    (u : Wall F v d w) (l : Beam F v i) (r : Beam F w j) (o : Accept d i j) :
    Shut F (region s v w d i j) :=
  shutPort _ g a b u l r (by cases d <;> rfl) o.1 o.2

theorem allShut (a : Shell s k F v w x y E j W S r₁ r₂ r₃ r₄)
    (o : Compatible j r₁ r₂ r₃ r₄) : ∀q∈faces s v w x y j r₁ r₂ r₃ r₄, Shut F q := by
  obtain ⟨k,m,n,l,r⟩ := o
  simp [faces]
  exact ⟨shutCenter a k,shutRegion a.meter a.a a.b a.ab a.ra a.rb m,
    shutRegion a.meter a.b a.c a.bc a.rb a.rc n,shutRegion a.meter a.c a.z a.cz a.rc a.rz l,
    shutRegion a.meter a.z a.a a.za a.rz a.ra r⟩

end Crown69
