import Plus.GridRows
import Plus.LocalRing
open Poly.Spectrum Mixed
namespace Screen
set_option maxHeartbeats 1400000
variable {r : Row} {I J : List Nat} {i : Nat} {u : Nat → Rat} {b : Bool}
theorem envelope (r : Row) (h : Boxed I u) :
    r.eval I u ≤ (r.bound I:Rat) ∧
    (r.eval I u=(r.bound I:Rat) → ∀ j∈I, r.a j=0) := by
  induction I with
  | nil => simp [Row.eval,Row.bound,total];grind
  | cons i I ih =>
    simp only [Boxed,List.forall_mem_cons] at h
    obtain ⟨a,d⟩ := ih h.2
    obtain ⟨x,y⟩ := variableBound (a:=r.a i) h.1.1 h.1.2
    have p : r.eval (i::I) u=(r.a i:Rat)*u i+r.eval I u := by
      simp only [Row.eval,total];grind
    have q : (r.bound (i::I):Rat)=(r.a i).natAbs+(r.bound I:Rat) := by
      simp only [Row.bound,total,Rat.intCast_add,Rat.intCast_natCast];grind
    rw [p,q,List.forall_mem_cons]
    refine ⟨by grind,fun e => ⟨by grind,d (by grind)⟩⟩

theorem boxRule (w : r.holds I u b) (h : Boxed I u) :
    0<r.bound I ∨ (r.bound I=0 ∧ b=false ∧ ∀ i∈I, r.a i=0) := by
  obtain ⟨a,d⟩ := envelope r h
  obtain ⟨x,y⟩ := w
  have k : 0≤r.bound I := Rat.intCast_nonneg.mp (by grind)
  by_cases e : 0<r.bound I
  · exact .inl e
  have t : r.bound I=0 := by omega
  rw [t] at a d
  simp only [Rat.intCast_zero] at a d
  exact .inr ⟨t,by grind,d (by grind)⟩

theorem coordinate (w : r.holds I u b) (h : Boxed I u) (p : I.Perm (i::J)) :
    0≤r.test i J (u i) := by
  have hw : 0≤r.eval (i::J) u := by
    have a := w.1
    unfold Row.eval at *
    rwa [reorder _ p] at a
  have k := (envelope (u:=u) (I:=J) r (by
    intro j l;exact h j (p.mem_iff.mpr (by simp [l])))).1
  have g : 0≤(r.a i:Rat)*u i+(r.bound J:Rat) := by
    simp only [Row.eval,total] at hw k;grind
  have y := Rat.mul_nonneg g (show 0≤((u i).den:Rat) from Rat.natCast_nonneg)
  apply Rat.intCast_nonneg.mp
  simp only [Row.test,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,←Contact.O.reduced]
  grind
#print axioms boxRule
#print axioms coordinate
end Screen
