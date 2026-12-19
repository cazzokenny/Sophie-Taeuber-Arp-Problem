import Plus.Symmetry
open Poly Peel
namespace Junction
/-! Six choices of the outward normal of the smaller cap. Levels
are the nonnegative distances from the central line in support units. -/
inductive Axis | xp | xn | yp | yn | zp | zn
def test (d : Axis) (q : Cell) : Int := match d with
  | .xp => q.x
  | .xn => -q.x-1
  | .yp => q.y
  | .yn => -q.y-1
  | .zp => q.z
  | .zn => -q.z-1

def facing (d : Axis) (p : Box) : Box := match d with
  | .xp => p
  | .xn => turns p 3
  | .yp => turns p 2
  | .yn => turns p 5
  | .zp => turn p
  | .zn => turns p 4

theorem congruent (d : Axis) (p : Box) : Cong p (facing d p) := by
  cases d
  · exact .refl _
  · exact orientation p 3
  · exact orientation p 2
  · exact orientation p 5
  · exact .turn _
  · exact orientation p 4

theorem centralLine (d : Axis) {s t : Int} {k : Nat} {a : Box} (f : Free k)
    (lo : 0≤t) (hi : t<s) (ha : equal s k a)
    (e : ∀ q, a.has q ↔ (hex s).has q ∧ t≤test d q) : t=0 := by
  have ok : (facing d (cap s (s-t))).ok := by
    cases d <;> simp only [facing,turns,turn,cap,Box.ok] <;> omega
  have l : a=facing d (cap s (s-t)) := by
    apply ext ha.1 ok
    intro q;rw [e]
    have := q.low;have := q.high
    cases d <;> simp only [facing,turns,turn,cap,test,Box.has,hex] <;> omega
  obtain ⟨_,i,h⟩ := ha
  unfold weight at h
  rw [l,←(congruent d _).sameArea] at h
  have := chord (s:=s) (i:=i) (r:=s-t) f (by omega) (by omega) h
  omega
#print axioms centralLine
end Junction
