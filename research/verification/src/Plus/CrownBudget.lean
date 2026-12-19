import Plus.CrownCap
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Perim08
/-- u and v are two unit supports, h is the actual directed length.
    The mask is 1 at a missing side, 0 at a present one. -/
structure Slot where
  mask : Rat
  flag : mask=0 ∨ mask=1
  u : Rat
  v : Rat
  h : Rat
  left : Boxed (1+mask) u
  right : Boxed (1+mask) v
  actual : Cap 2 h
  absent : mask=1 → h=0

def fits (l t r : Slot) := t.mask=1 → t.v=l.v+r.v
def term (l t r : Slot) := t.u*(l.v+r.v-t.v)

theorem slotCap (l t r : Slot) (g : fits l t r) :
    Boxed (3+l.mask+r.mask-3*t.mask) (term l t r) := by
  have a := l.flag
  have b := r.flag
  rcases t.flag with e|e
  · exact (t.left.mul ((l.right.add r.right).sub t.right)).up (by rw [e];grind)
  unfold term;rw [g e]
  rw [show t.u*(l.v+r.v-(l.v+r.v))=0 by grind]
  exact Boxed.zero.up (by grind)

theorem slotReal (t : Slot) : Cap 2 (t.u*t.h) := by
  rcases t.flag with e|e
  · exact (t.left.1.mul t.actual).up (by grind)
  rw [t.absent e,show t.u*0=0 by grind]
  exact Cap.zero.up (by decide)

structure Piece where
  s : Face Slot
  a : fits s.f s.a s.b
  b : fits s.a s.b s.c
  c : fits s.b s.c s.d
  d : fits s.c s.d s.e
  e : fits s.d s.e s.f
  f : fits s.e s.f s.a

def Piece.eval (p : Piece) :=
  let s := p.s
  term s.f s.a s.b+term s.a s.b s.c+term s.b s.c s.d+
  term s.c s.d s.e+term s.d s.e s.f+term s.e s.f s.a
def Piece.live (p : Piece) :=
  let s := p.s
  s.a.u*s.a.h+s.b.u*s.b.h+s.c.u*s.c.h+s.d.u*s.d.h+s.e.u*s.e.h+s.f.u*s.f.h

theorem Slot.nn (s : Slot) : 0≤s.mask := by rcases s.flag with e|e <;> grind

theorem Piece.eighteen (p : Piece) : Boxed 18 p.eval := by
  have h := (((((slotCap _ _ _ p.a).add (slotCap _ _ _ p.b)).add
    (slotCap _ _ _ p.c)).add (slotCap _ _ _ p.d)).add
      (slotCap _ _ _ p.e)).add (slotCap _ _ _ p.f)
  exact h.up (by
    have a := p.s.a.nn;have b := p.s.b.nn;have c := p.s.c.nn
    have d := p.s.d.nn;have e := p.s.e.nn;have f := p.s.f.nn
    grind)

theorem Piece.twelve (p : Piece) : Cap 12 p.live := by
  have h := (((((slotReal p.s.a).add (slotReal p.s.b)).add (slotReal p.s.c)).add
    (slotReal p.s.d)).add (slotReal p.s.e)).add (slotReal p.s.f)
  exact h.up (by grind)
end Exchange37
