import Plus.CrownCross
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {f g w : Vec} {r s : Rat}

theorem Vec.capDot (u v : Vec) (x : u.every (Cap r)) (y : v.every (Cap s)) :
    Cap (3*r*s) (u.dot v) :=
  (((x.1.mul y.1).add (x.2.1.mul y.2.1)).add (x.2.2.mul y.2.2)).up (by grind)

theorem Vec.boxDot (u v : Vec) (x : u.every (Boxed r)) (y : v.every (Boxed s)) :
    Boxed (3*r*s) (u.dot v) :=
  (((x.1.mul y.1).add (x.2.1.mul y.2.1)).add (x.2.2.mul y.2.2)).up (by grind)

theorem Vec.capCross (x : f.every (Boxed r)) (y : g.every (Boxed r)) :
    (f.cross g).every (Boxed (2*r^2)) := by
  have t : r*r+r*r=2*r^2 := by grind
  rw [←t]
  exact ⟨(x.2.1.mul y.2.2).sub (x.2.2.mul y.2.1),
    (x.2.2.mul y.1).sub (x.1.mul y.2.2),(x.1.mul y.2.1).sub (x.2.1.mul y.1)⟩

structure Gram where
  a : Vec
  b : Vec
  c : Vec

def Gram.act (m : Gram) (v : Vec) : Vec := ⟨m.a.dot v,m.b.dot v,m.c.dot v⟩
def Gram.value (m : Gram) (v : Vec) := v.dot (m.act v)

theorem Gram.homogeneous (m : Gram) (v : Vec) (t : Rat) :
    m.value (v.scale t)=t^2*m.value v := by
  simp only [value,act,Vec.dot_scale]
  simp only [Vec.dot,Vec.scale];grind

theorem Gram.bound (m : Gram) (x : m.a.every (Boxed r)) (y : m.b.every (Boxed r))
    (z : m.c.every (Boxed r)) (u : w.every (Boxed s)) :
    Boxed (r*(3*s)^2) (m.value w) :=
  (w.boxDot (m.act w) u (s:=3*r*s)
    ⟨m.a.boxDot w x u,m.b.boxDot w y u,m.c.boxDot w z u⟩).up (by grind)

theorem asBox {n : Nat} (h : f.every (Measured n)) :
    f.every (Boxed (18*n)) := ⟨h.1.bound,h.2.1.bound,h.2.2.bound⟩
theorem asCap {n : Nat} (h : f.every (Actual n)) :
    f.every (Cap (12*n)) := ⟨h.1.bound,h.2.1.bound,h.2.2.bound⟩

theorem coefficients {n : Nat} (x : f.every (Measured n)) (y : g.every (Measured n)) :
    (f.cross g).every (Boxed (648*(n:Rat)^2)) := by
  rw [show 648*(n:Rat)^2=2*(18*n)^2 by grind]
  exact Vec.capCross (asBox x) (asBox y)
end Exchange37
