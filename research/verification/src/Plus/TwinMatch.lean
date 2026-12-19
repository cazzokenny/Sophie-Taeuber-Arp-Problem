import Plus.TwinDepth
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {F H : Figure} {s t : Row} {i : Axis}

theorem test (l : Large p) (b : Bank p s t) (m : O p s.v) (n : O p t.v)
    (d : ¬O p s.u) (e : ¬O p (p*(s.u*s.h))) (r : Rat) :
    tiny p ((flag p s r s.hi-flag p s r s.lo)+
      (flag p s r t.hi-flag p s r t.lo)*(t.u*s.u⁻¹)) := by
  let w := flag p s r
  have v (z) : O p (w z) := flagO _ _ _ _
  obtain ⟨L,f,c⟩ := b
  have j := tinySum (x:=s.u⁻¹) (L:=L) (f:=score w) (fun z h => flagSlab l (f z h) e r)
  have h := ((l.smallInv d).scale ((v 1).sub (v (-1)))).sub j
  rw [←c] at h
  have u := (l.smallInv d).scale ((((v s.hi).add (v s.lo)).mul m).add
    (((v t.hi).add (v t.lo)).mul n))
  apply (h.sub u).change
  change _ = (w s.hi-w s.lo)+(w t.hi-w t.lo)*(t.u*s.u⁻¹)
  unfold score
  let a := w s.hi-w s.lo
  calc
    _ = a*(s.u*s.u⁻¹)+(w t.hi-w t.lo)*(t.u*s.u⁻¹) := by unfold a;grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (Fork.nz d)];unfold a;grind

theorem apart (l : Large p) (v : s.h≠0) (r : Rat) :
    ¬(near p s s.hi r ∧ near p s s.lo r) := by
  rintro ⟨a,b⟩
  unfold near at *
  apply l.one
  apply (b.sub a).change
  calc
    _ = s.h*s.h⁻¹ := by simp only [Row.h];grind
    _ = _ := Rat.mul_inv_cancel _ v

theorem atSelf (p : Nat) (s : Row) (r : Rat) : near p s r r :=
  (tiny.zero p).change (by grind)

def signed (p : Nat) (x : Rat) := tiny p (x-1) ∨ tiny p (x-(-1))

theorem paired (l : Large p) (b : Bank p s t) (m : O p s.v) (n : O p t.v)
    (d : ¬O p s.u) (e : ¬O p (p*(s.u*s.h))) :
    signed p (t.u*s.u⁻¹) ∧ tiny p ((t.u*s.u⁻¹)*(t.h*s.h⁻¹)+1) := by
  have z : s.h≠0 := by intro q;apply e;rw [q];exact (O.zero _).change (by grind)
  have a := test l b m n d e s.hi
  have c := test l b m n d e s.lo
  have h := atSelf p s s.hi
  have k := atSelf p s s.lo
  have o : ¬near p s s.hi s.lo := fun f => apart l z _ ⟨f,k⟩
  have u : ¬near p s s.lo s.hi := fun f => apart l z _ ⟨h,f⟩
  simp only [flag,if_pos h,if_neg o,if_pos k,if_neg u] at a c
  have j : near p s s.lo t.hi ∨ near p s s.lo t.lo := by
    by_cases f : near p s s.lo t.hi
    · exact .inl f
    by_cases r : near p s s.lo t.lo
    · exact .inr r
    rw [if_neg f,if_neg r] at c
    exact False.elim (l.one (c.neg.change (by grind)))
  have R := Rat.mul_inv_cancel _ z
  by_cases f : near p s s.hi t.hi
  · have w := j.resolve_left (fun g => apart l z _ ⟨f,g⟩)
    have y : ¬near p s s.hi t.lo := fun g => apart l z _ ⟨g,w⟩
    rw [if_pos f,if_neg y] at a
    have r : tiny p (t.u*s.u⁻¹-(-1)) := a.change (by grind)
    have v : tiny p (t.h*s.h⁻¹-1) := by
      unfold near at w f
      apply (f.sub w).change
      simp only [Row.h] at R ⊢;grind
    exact ⟨.inr r,(r.product v (oneO _).neg (oneO _)).change (by grind)⟩
  rw [if_neg f] at a
  by_cases q : near p s s.hi t.lo
  · have w := j.resolve_right (fun g => apart l z _ ⟨q,g⟩)
    rw [if_pos q] at a
    have r : tiny p (t.u*s.u⁻¹-1) := a.neg.change (by grind)
    have v : tiny p (t.h*s.h⁻¹-(-1)) := by
      unfold near at q w
      apply (w.sub q).change
      simp only [Row.h] at R ⊢;grind
    exact ⟨.inl r,(r.product v (oneO _) (oneO _).neg).change (by grind)⟩
  rw [if_neg q] at a;exact False.elim (l.one (a.change (by grind)))
end Two20
