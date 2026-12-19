import Plus.CrownGram
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
/-- Three chosen unit columns. The two pairing rows concern the union.
    The three Gram rows and the mixed row concern the first group only. -/
structure Data (s : Nat) where
  f : Vec
  g : Vec
  q : Gram
  b : Vec
  first : f.every (Measured s)
  second : g.every (Measured s)
  row1 : q.a.every (Measured s)
  row2 : q.b.every (Measured s)
  row3 : q.c.every (Measured s)
  live : b.every (Actual s)

variable {s : Nat}

theorem Data.small (d : Data s) :
    Boxed (68024448*(s:Rat)^5) (d.q.value (d.f.cross d.g)) ∧
    Cap (23328*(s:Rat)^3) (d.b.dot (d.f.cross d.g)) := by
  have e := coefficients d.first d.second
  have u := d.q.bound (asBox d.row1) (asBox d.row2) (asBox d.row3) e
  have h := d.b.capDot (d.f.cross d.g) (asCap d.live)
    (s:=648*(s:Rat)^2) ⟨e.1.1,e.2.1.1,e.2.2.1⟩
  exact ⟨u.up (by grind),h.up (by grind)⟩

def Scaled (s : Nat) (a b : Rat) :=
  ∃t : Rat,t≠0 ∧ Boxed (10^8*(s:Rat)^5) (t^2*a) ∧ Cap (10^8*(s:Rat)^3) (t*b)

theorem Data.scale (d : Data s) (w : Vec) (r : independent d.f d.g)
    (u : ¬null w) (a : d.f.dot w=0) (b : d.g.dot w=0) :
    Scaled s (d.q.value w) (d.b.dot w) := by
  obtain ⟨t,z,e⟩ := scale_exists r u a b
  refine ⟨t,z,?_⟩
  rw [←Gram.homogeneous,←Vec.dot_scale,e]
  have n : 0≤(s:Rat) := by exact_mod_cast Nat.zero_le _
  have p := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=(s:Rat))) n
  have q := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=(s:Rat))) p
  exact ⟨d.small.1.up (by grind),d.small.2.up (by grind)⟩
end Exchange37
