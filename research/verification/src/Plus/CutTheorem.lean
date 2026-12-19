import Plus.CutOrder
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


/-- Exactly one support perpendicular to the prescribed axis has
collapsed for a pentagon. This test allows either endpoint. -/
def parallel (i : Two20.Axis) (q : Box) := flatEnd (orient i q)

/-- The list order of the two pentagons need not match the orientation. -/
def FourArms (s m : Int) (p : Nat) (ps : List Box) (C D : Box) :=
  Layout s (lengthDiff C) m p ps C D ∨ Layout s (lengthDiff D) m p ps D C

theorem horizontal (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s p ps)
    (e : exceptions ps=[C,D]) (a : Poly.sides C=5) (b : Poly.sides D=5)
    (c : flatEnd C) (d : flatEnd D) (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) :
    ¬O p (imbalance s C) ∧ O p (p*imbalance s C) ∧ ¬tiny p (p*imbalance s C) ∧
    (r:Rat)/p≤imbalance s C ∧
    (imbalance s C=(r:Rat)/p → FourArms s m p ps C D) := by
  rcases opposed g e c d with t|t
  · have f := bySides (capsFrom ⟨hp,lp⟩ g e t) a b
    obtain ⟨i,j,l,o,y⟩ := theoremB hp lp g e t f h v
    obtain ⟨z,x⟩ := divideBound (by omega) o
    exact ⟨i,j,l,z,fun w => .inl (y (x w))⟩
  obtain ⟨g',e'⟩ := reverseGrid g e
  have f := bySides (capsFrom ⟨hp,lp⟩ g' e' t) b a
  obtain ⟨i,j,l,o,y⟩ := theoremB hp lp g' e' t f h v
  obtain ⟨z,x⟩ := divideBound (by omega) o
  rw [←sameBalance g e]
  exact ⟨i,j,l,z,fun w => .inr (restoreOrder (y (x w)))⟩

/-- Study 20, Theorem B in all three lattice directions. The rotation
or reflection used to state the equality case is prescribed by i.
Pentagon status is counted from the six actual support lengths. -/
theorem theoremBGrid (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s p ps)
    (e : exceptions ps=[C,D]) (a : Poly.sides C=5) (b : Poly.sides D=5)
    (i : Two20.Axis) (c : parallel i C) (d : parallel i D)
    (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) :
    ¬O p (imbalance s C) ∧ O p (p*imbalance s C) ∧ ¬tiny p (p*imbalance s C) ∧
    (r:Rat)/p≤imbalance s C ∧
    (imbalance s C=(r:Rat)/p →
      FourArms s m p (ps.map (orient i)) (orient i C) (orient i D)) := by
  obtain ⟨w,u⟩ := orientGrid i g e
  have z := horizontal hp lp w u ((orientSides i C).trans a) ((orientSides i D).trans b) c d h v
  rw [orientBalance] at z
  exact z
end Cut20
