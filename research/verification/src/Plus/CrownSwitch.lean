import Plus.CrownBasis
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {u v w f g : Vec}

theorem detects_all {r : Vec} (h : u.dot (v.cross w)≠0)
    (a : r.dot u=0) (b : r.dot v=0) (c : r.dot w=0) : null r := by
  have z (t : Vec) : r.dot t=0 := by
    obtain ⟨s,rfl⟩ := cramer u v w t h
    rw [←read_mix]
    simp only [read3,a,b,c];unfold Vec.dot;simp only;grind
  have x := z ⟨1,0,0⟩
  have y := z ⟨0,1,0⟩
  have k := z ⟨0,0,1⟩
  simp only [Vec.dot,null] at x y k ⊢;grind

theorem change_rows (h : u.dot (v.cross w)≠0) (r : independent f g) :
    independent (read3 u v w f) (read3 u v w g) := by
  intro a b x y z
  let s := Vec.mk (a*f.x+b*g.x) (a*f.y+b*g.y) (a*f.z+b*g.z)
  have e (i : Vec) : s.dot i=a*f.dot i+b*g.dot i := by simp only [s,Vec.dot];grind
  have j := detects_all (r:=s) h (by rw [e];exact x) (by rw [e];exact y) (by rw [e];exact z)
  exact r a b j.1 j.2.1 j.2.2

def Gram.bl (m : Gram) (u v : Vec) := u.dot (m.act v)

def Gram.restrict (m : Gram) (u v w : Vec) : Gram :=
  let row := fun z => Vec.mk (m.bl z u) (m.bl z v) (m.bl z w)
  ⟨row u,row v,row w⟩

theorem Gram.readRow (m : Gram) (u v w t a : Vec) :
    (Vec.mk (m.bl a u) (m.bl a v) (m.bl a w)).dot t=m.bl a (mix u v w t) := by
  simp only [bl,act,mix,Vec.dot];grind

theorem Gram.readValue (m : Gram) (u v w t : Vec) :
    (m.restrict u v w).value t=m.value (mix u v w t) := by
  simp only [value,restrict,act,m.readRow]
  simp only [bl,act,mix,Vec.dot];grind
end Exchange37
