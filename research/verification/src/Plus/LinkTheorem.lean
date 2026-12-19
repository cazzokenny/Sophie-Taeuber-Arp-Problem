import Plus.LinkLayout
import Plus.LinkHalf
open Poly Peel
namespace Link
set_option maxHeartbeats 2600000
variable {p m a b c e : Nat} {s r w h t : Rat}

/-- The two middle regions in the original oblique coordinates. -/
def Bottom (w s r t x y : Rat) :=
  0≤x ∧ x≤w ∧ 0≤y ∧ y≤t ∧ s≤x ∧ x+y≤w-r+t
def Top (w h s r t x y : Rat) :=
  0≤x ∧ x≤w ∧ t≤y ∧ y≤h ∧ x≤w-r ∧ s+t≤x+y

def Congruent (w h s r t : Rat) :=
  ∀ x y : Rat,
    (Bottom w s r t x y ↔ Trap.Inside t (w-s-r+t) y (x-s)) ∧
    (Top w h s r t x y ↔ Trap.Inside t (w-s-r+t) (h-y) (w-r-x)) ∧
    (Bottom w s r t x y ↔ Top w h s r t (w+s-r-x) (h-y))

theorem Layout.bases (g : Layout p m w h s r t a b c e) (hp : IsPrime p)
    (lp : 11≤p) (sm : 3*m<p) :
    w=1 ∧ 2*t=h ∧ c=e ∧ a+b+2*c=m ∧ Congruent w h s r t ∧
      Short p m t ∧ Long p m c (w-s-r+t) := by
  obtain ⟨W,H,Q,x,y⟩ := g.classify hp lp sm
  have D := g.box
  have G : Congruent w h s r t := by
    intro X Y
    simp only [Bottom,Top,Trap.Inside]
    grind
  have A := g.left;have B := g.right;have C := g.bottom;have E := g.top
  rw [capR (Rat.le_of_lt x)] at A E
  rw [capR (Rat.le_of_lt y)] at B C
  rw [←Q] at A B E H
  have Z : c=e := Rat.natCast_inj.mp (by grind)
  have R : a+b+2*c=m := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat];rw [W] at C E;grind)
  have K : Short p m t := by unfold Short;grind
  have J : Long p m c (w-s-r+t) := by
    unfold Long
    have T := congrArg (fun z : Rat => p*z) C
    have P := congrArg (fun z : Rat => z^2) H
    have L := congrArg (fun z : Rat => z*p*(w-s-r+t)) H
    dsimp only at T P L;grind
  exact ⟨W,Q,Z,R,G,K,J⟩

/-- Study 14, Theorem 5. The diagonal alternative is recorded separately
as Link.diagonal. The middle branches need not share a box refinement rule. -/
theorem linked {B D : Trap.Boxes} {xs ys : List Trap.Tile}
    (hp : IsPrime p) (lp : 11≤p) (lm : 2≤m) (sm : 3*m<p)
    (g : Layout p m w h s r t a b c e)
    (bottom : Trap.Branch B p t c (w-s-r+t) xs)
    (top : Trap.Branch D p (h-t) e (w-s-r+(h-t)) ys) :
    w=1 ∧ 2*t=h ∧ Congruent w h s r t ∧
      (∃ z, Trap.Tile.trapezoid t z∈xs ∧ Trap.Tile.trapezoid t z∈ys) ∧ ¬(xs++ys).Nodup := by
  obtain ⟨W,T,L,N,F,K,J⟩ := g.bases hp lp sm
  rw [show h-t=t by grind,←L] at top
  obtain ⟨z,l,d⟩ := sharedShape hp lp (by omega) sm K J (by omega) bottom top
  exact ⟨W,T,F,⟨z,l,d⟩,Trap.common l d⟩
#print axioms Layout.bases
#print axioms linked
end Link
