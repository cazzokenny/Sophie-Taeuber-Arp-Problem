import Plus.TridentFrame
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2200000
variable {q p : Nat} {b C D t s U : Rat}

/-- The error is kept as a product. This avoids any convention for the
valuation of zero and retains an extra factor at the small primes. -/
structure Lead (q : Nat) (b C t s : Rat) : Prop where
  coeff : O q t
  err : O q (2*b-t*C)
  sq : Small q (4*b^2-t^2*C^2-2*t*s*C)

theorem makeLead (h : IsPrime q) (u : ¬O q C) (i : O q t) (v : O q s)
    (m : Small q (C*(2*b-t*C-s))) : Lead q b C t s := by
  have e : O q (2*b-t*C) := ((m.cut h u).add v).change (by grind)
  exact ⟨i,e,((small e.sq).add (m.mul ((twoO _).mul i))).change (by grind)⟩

theorem Right.first (r : Right p b C D) (h : IsPrime q) (a : O q D) :
    Small q (C*(2*b-C-2)) :=
  (((small a.sq).sub (small (oneO q))).sub (r.T h)).change (by grind)

theorem Right.second (r : Right p b C D) (h : IsPrime q) (a : ¬O q D) (v : D≤1) :
    O q (C+D) ∧ Small q (C*(2*b-2*C)) := by
  have s := r.up h v
  have e := s.cut h a
  have y : Small q (D^2-(1-C)^2) := nearSquare (s.change (by grind)) (e.change (by grind))
  exact ⟨(e.add (oneO _)).change (by grind),(y.sub (r.T h)).change (by grind)⟩

theorem Right.third (r : Right p b C D) (h : IsPrime q) (a : ¬O q D) (v : ¬D≤1) :
    O q (D+2*C) ∧ Small q (C*(2*b-5*C-2)) := by
  have s := r.down h v
  have e := s.cut h a
  have y : Small q (D^2-(-2*C)^2) := nearSquare (s.change (by grind)) (e.change (by grind))
  exact ⟨e,((y.sub (r.T h)).sub (small (oneO q))).change (by grind)⟩

theorem Right.cases (r : Right p b C D) (h : IsPrime q) (u : ¬O q C) :
    (O q D ∧ Lead q b C 1 2) ∨
    (¬O q D ∧ D≤1 ∧ O q (C+D) ∧ Lead q b C 2 0) ∨
    (¬O q D ∧ ¬D≤1 ∧ O q (D+2*C) ∧ Lead q b C 5 2) := by
  by_cases a : O q D
  · exact .inl ⟨a,makeLead h u (oneO _) (twoO _) ((r.first h a).change (by grind))⟩
  by_cases d : D≤1
  · obtain ⟨x,y⟩ := r.second h a d
    exact .inr (.inl ⟨a,d,x,makeLead h u (twoO _) (O.zero q) (y.change (by grind))⟩)
  obtain ⟨x,y⟩ := r.third h a d
  exact .inr (.inr ⟨a,d,x,makeLead h u (by simpa using integer q 5) (twoO _) y⟩)

/-- In either of the last two left-hand sign regimes the two outer
variables have a pole simultaneously. -/
def middle (U b C : Rat) := U^2-C^2+4*b+3

theorem leftPole (h : IsPrime q) (u : ¬O q C) (g : Lead q b C t s)
    (v : Small q (middle U b C)) : ¬O q U := by
  intro j
  have m : soft q (C*(C+ -(2*t))) := by
    apply (((mild j.sq).add (mild (threeO q))).add
      (mild ((twoO q).mul g.err))).sub v.base |>.change
    unfold middle;grind
  exact u (nonpole h ((twoO q).mul g.coeff).neg m)

end Trident
