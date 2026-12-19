import Plus.CrownBudget
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Poly.Spectrum
/-- Unit-cycle pairing on a subfamily of at most s tiles. -/
def Measured (s : Nat) (a : Rat) :=
  ∃ l : List Piece, l.length≤s ∧ total Piece.eval l=a
def Actual (s : Nat) (b : Rat) :=
  ∃ l : List Piece, l.length≤s ∧ total Piece.live l=b

theorem lengths (l : List Piece) :
    Boxed (18*l.length) (total Piece.eval l) ∧
    Cap (12*l.length) (total Piece.live l) := by
  induction l with
  | nil =>
    simp only [List.length_nil,total]
    exact ⟨Boxed.zero.up (by grind),Cap.zero.up (by grind)⟩
  | cons p l ih =>
    rw [total,total,List.length_cons]
    exact ⟨(p.eighteen.add ih.1).up (by grind),(p.twelve.add ih.2).up (by grind)⟩

theorem Measured.bound {s x} (h : Measured s x) : Boxed (18*s) x := by
  obtain ⟨l,b,rfl⟩ := h
  have c : (l.length:Rat)≤s := by exact_mod_cast b
  exact (lengths l).1.up (by grind)

theorem Actual.bound {s x} (h : Actual s x) : Cap (12*s) x := by
  obtain ⟨l,b,rfl⟩ := h
  have c : (l.length:Rat)≤s := by exact_mod_cast b
  exact (lengths l).2.up (by grind)

structure Vec where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq

def Vec.dot (v w : Vec) := v.x*w.x+v.y*w.y+v.z*w.z
def Vec.scale (t : Rat) (v : Vec) : Vec := ⟨t*v.x,t*v.y,t*v.z⟩
def Vec.every (P : Rat → Prop) (v : Vec) := P v.x ∧ P v.y ∧ P v.z
def Vec.cross (v w : Vec) : Vec :=
  ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩
def null (u : Vec) := u.x=0 ∧ u.y=0 ∧ u.z=0
def independent (f g : Vec) :=
  ∀a b : Rat, a*f.x+b*g.x=0 → a*f.y+b*g.y=0 → a*f.z+b*g.z=0 → a=0 ∧ b=0

theorem Vec.dot_scale (v w : Vec) (t : Rat) :
    v.dot (w.scale t)=t*v.dot w := by simp only [scale,dot];grind

theorem Vec.cross_orth (f g : Vec) :
    f.dot (f.cross g)=0 ∧ g.dot (f.cross g)=0 := by
  simp only [cross,dot];grind
end Exchange37
