import Plus.CutTotals
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (H : Data p s k ps C D)
include H


/-- The other order of the two adjacent blocks. Work in the z coordinate
to avoid any symmetry assumption on the list of tiles. -/
theorem reverseBounds (d : C.d<D.c) (a : topRank ps s C=t+k) (b : baseRank ps s k D=t) :
    t-s+k<C.f-k ∧ D.e+k<t := by
  unfold topRank at a;unfold baseRank at b
  have h := bounds H;have u := H.cap.pos;have r := H.g.side
  have A := H.cap.top;have Y := H.cap.bottom
  obtain ⟨o,v,_⟩ := regular H
  obtain ⟨f,g⟩ := thresholds H (by omega)
  obtain ⟨c,w⟩ := nearTop H (a:=D.c) (by omega) (by omega) (by omega) (by omega) v
  obtain ⟨e,l⟩ := nearBase H (a:=C.d) (by omega) (by omega) (by omega) (by omega) o
  obtain ⟨_,j⟩ := between H (by omega) d (by omega) (by intro n i j;omega) o v
  have s1 := f.bounds;have s2 := g.bounds
  have y : D.e+k≤t ∧ Reg p s (t-C.a) := by
    obtain ⟨x,xx⟩ := g.small.existsSlot (i:=t) (by omega) (by omega) r
    have i := g.survives xx
    rw [skip,if_neg (by omega)] at i
    obtain ⟨x1,z,m,n,_,_,q⟩ := j (t+k) (by omega) (by omega)
    have X := f.big.unique m (f.removed (by omega) (by omega))
    have Z := g.big.unique n i
    have vt := w _ _ xx
    have d1 : D.b≤x := by
      by_cases z1 : x<D.b
      · have r1 := g.big.slope (a:=x+1) (b:=D.b-k+k) (by have := i.lo;omega) (by omega) g.right
        have r2 := g.big.slope g.left (b:=D.b-k+k) (by omega) g.right
        have := i.after;omega
      omega
    refine ⟨by omega,?_⟩
    rw [show t-C.a=(t-x)+(z-x1) by omega]
    exact add vt.2.2 q
  have z : t-s+k≤C.f-k ∧ Reg p s (D.b-k-t) := by
    obtain ⟨x,xx⟩ := f.small.existsSlot (i:=t+k-1) (by omega) (by omega) r
    have i := f.survives xx
    rw [skip,if_pos (by omega)] at i
    obtain ⟨x1,z,m,n,_,_,q⟩ := j (t+k-1) (by omega) (by omega)
    have Z := g.big.unique n (g.removed (by omega) (by omega))
    have X := f.big.unique m i
    have vt := l _ _ xx
    have u : x<C.a := by
      by_cases o : C.a≤x
      · have := f.big.slope f.left o (by have := i.hi;omega)
        have := i.before;omega
      omega
    refine ⟨by omega,?_⟩
    rw [show D.b-k-t=z-x1+(x-(t+k-1)) by omega]
    exact add q vt.2.2
  have v1 : C.d-(t-C.a)+s≠k := by
    intro i;apply pole H;rw [←i];exact add (diff o y.2) (regularSides p s r).2.1
  have v2 : 0-(D.b-k-t+D.c)≠k := by
    intro i;apply pole H;rw [←i];exact diff (regularSides p s r).1 (add z.2 v)
  omega
end Cut20
