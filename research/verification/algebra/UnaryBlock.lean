import LocalTable
open Sparse97 Local102
namespace Unary103
set_option maxHeartbeats 1500000

structure Core where
  size : Nat
  row : List Int
  variableNo : Nat
  factors : List Prime98.Factor

def extend (c : Core) (before after : List (List Int)) : Entry :=
  ⟨List.range c.size, before ++ (c.row::after), [], c.variableNo, [(-2,before.length)], c.factors⟩

theorem pick (c : Core) (a b : List (List Int)) :
    fetch (extend c a b).P a.length=quad (List.range c.size) c.row := by
  simp [fetch,Entry.P,extend,rows]

theorem keep (c : Core) (a b : List (List Int)) :
    chain (extend c a b).P (extend c a b).steps=[quad (List.range c.size) c.row] := by
  change [fetch (extend c a b).P a.length]=_
  rw [pick]

theorem invariant (c : Core) (a b : List (List Int)) :
    (extend c a b).accept=(extend c [] []).accept := by
  simp only [Entry.accept,certify,Entry.proof,keep]
  rfl

/-- Each digit stores a coefficient shifted by 128, constant width per row. -/
def unpack : Nat → Nat → List Int
 | 0,_ => []
 | n+1,w => (((w%256 : Nat):Int)-128) :: unpack n (w/256)

abbrev Slot := Nat × List Nat × List Nat
abbrev Cases := List (Nat × Option Entry)
def pack (c : Core) (s : Slot) : Nat × Option Entry :=
 (s.1,some (extend c (s.2.1.map (unpack c.row.length)) (s.2.2.map (unpack c.row.length))))

def Valid (l : Cases) := ∀r∈l,r.2.any Entry.accept=true
theorem block {c : Core} (h : (extend c [] []).accept=true) (l : List Slot) :
    Valid (l.map (pack c)) := by
  intro r hr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  exact (invariant c _ _).trans h

theorem append {x y : Cases} (a : Valid x) (b : Valid y) : Valid (x++y) := by
  intro r h
  exact (List.mem_append.mp h).elim (a r) (b r)

def unpackOne (r : Nat × Chart99.Tape) : Nat × Option Entry := (r.1,parseEntry r.2)

theorem one {r : Nat × Chart99.Tape} (a : good [r]=true) : Valid [unpackOne r] := by
  intro u m
  obtain rfl := List.mem_singleton.mp m
  exact List.all_eq_true.mp a r (List.mem_singleton_self r)

#print axioms invariant
#print axioms block
end Unary103
