import Plus.TwinSigns
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {F H : Figure} {s t : Row} {i : Axis}

noncomputable def moment (p : Nat) (r t : Rat) : Rat := by
  classical exact if O p (t-r) then t-r else 0
theorem momentO (p : Nat) (r t : Rat) : O p (moment p r t) := by
  unfold moment;split
  · assumption
  exact O.zero p

def bitCount (p : Nat) (x : Rat) := ∃ k : Nat,k≤1 ∧ tiny p (p*x-3*k)
theorem zeroBit (u : tiny p (p*x)) : bitCount p x :=
  ⟨0,by decide,u.change (by simp;grind)⟩
theorem oneBit (u : tiny p (p*x-3)) : bitCount p x :=
  ⟨1,by decide,u.change (by simp)⟩

theorem unitClasses (p : Nat) (s : Row) (r : Rat) (u : O p s.h) :
    O p (s.hi-r) ↔ O p (s.lo-r) := by
  unfold Row.h at u
  exact ⟨fun h => (h.sub u).change (by grind),fun h => (h.add u).change (by grind)⟩

theorem slabBit (l : Large p) (r : Rat) (h : slab p s) : bitCount p (score (moment p r) s) := by
  by_cases u : O p s.h
  · have g := unitClasses p s r u
    simp only [score,moment,g,h.1]
    split
    · apply oneBit
      have := h.2;unfold Row.h at this;exact (tiny.zero p).change (by grind)
    apply zeroBit;exact (tiny.zero p).change (by grind)
  apply zeroBit
  apply (((l.smallInv u).scale (threeO _)).mul ((momentO p r s.hi).sub (momentO p r s.lo))).change
  rw [←h.ident];unfold score;rw [h.1];grind

theorem slabMoment (l : Large p) (r : Rat) (L : List Row) (h : ∀ z∈L,slab p z) :
    ∃ k : Nat, k≤L.length ∧ tiny p ((p:Rat)*total L (score (moment p r))-3*k) := by
  induction L with
  | nil => exact ⟨0,by decide,(tiny.zero p).change (by simp [nil];grind)⟩
  | cons z L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨u,v,w⟩ := ih h.2
    obtain ⟨i,a,b⟩ := slabBit l r h.1
    exact ⟨u+i,by rw [List.length_cons];omega,(w.add b).change (by rw [cons,Rat.natCast_add];grind)⟩

theorem poleInfo (g : Good p F) (m : mildFigure p F) (h : solo p F) (d : ¬O p (F i).u) :
    O p (F i).h ∧ tiny p (p*((F i).u*(F i).h)-3) := by
  obtain ⟨a,b⟩ := h i d
  exact ⟨(a.add b).change (g.span i).symm,
    (tiny.of ((m i).sq.sub (a.mul b))).change (by have := g.area i;grind)⟩

theorem poleMoment (v : O p s.v) (h : O p s.h) (k : tiny p (p*(s.u*s.h)-3))
    (r : Rat) (z : O p (s.lo-r)) : tiny p (p*score (moment p r) s-3) := by
  have a := (unitClasses p s r h).mpr z
  apply (k.add (tiny.of ((a.add z).mul v))).change
  simp only [moment,score,if_pos a,if_pos z,Row.h];grind

theorem figureBit (g : Good p F) (m : mildFigure p F) (h : solo p F) (i : Axis) (r : Rat) :
    bitCount p (score (moment p r) (F i)) := by
  by_cases u : O p (F i).u
  · apply zeroBit
    exact tiny.of (((momentO p r (F i).hi).mul (u.add (m i))).sub
      ((momentO p r (F i).lo).mul (u.sub (m i))))
  obtain ⟨a,b⟩ := poleInfo g m h u
  by_cases v : O p ((F i).lo-r)
  · exact oneBit (poleMoment (m i) a b r v)
  apply zeroBit
  have k := mt (unitClasses p (F i) r a).mp v
  simp only [score,moment,if_neg k,if_neg v]
  exact (tiny.zero p).change (by grind)

theorem nonzero (l : Large p) {k : Nat} (a : 0<k) (b : k<p) (c : tiny p (3*k)) : False := by
  have t : tiny p (k:Rat) := by
    apply (c.mul (l.integralInv l.three)).change
    rw [show 3*(k:Rat)*(3:Rat)⁻¹=3*(3:Rat)⁻¹*k by grind,Rat.mul_inv_cancel _ (by decide)];grind
  exact Junction.nondiv a b t.divides

/-- The endpoint identities alone suffice. No distinctness of the pieces is needed. -/
theorem obstruction (l : Large p) (g : Good p F) (u : Good p H) (b : Balance p F H)
    (m : mildFigure p F) (n : mildFigure p H) : False := by
  have h := oneDirection l g m u n b
  have e := oneDirection l u n g m (fun i => (b i).symm)
  obtain ⟨i,d⟩ := anyPole l g m
  let r := (F i).lo
  obtain ⟨L,f,c⟩ := b i
  have t := countBound l g u i L f (by rw [c];simp only [id];grind)
  obtain ⟨k,q,w⟩ := slabMoment l r L f
  obtain ⟨j,a,v⟩ := figureBit u n e i r
  obtain ⟨s,y⟩ := poleInfo g m h d
  have z := poleMoment (m i) s y r ((O.zero p).change (by unfold r;grind))
  have o := tiny.of ((momentO p r 1).sub (momentO p r (-1)))
  rw [←c] at o
  apply nonzero l (k:=k+1+j) (by omega) (by omega)
  apply (o.sub ((z.add v).add w)).change
  rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_ofNat];grind
end Two20
