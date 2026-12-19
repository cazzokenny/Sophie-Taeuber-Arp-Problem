import Plus.TwinRows
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {F H : Figure} {s t : Row} {i : Axis}

theorem mulCancel {k : Rat} (v : k≠0) (e : a*k=b*k) : a=b := by
  have h := congrArg (fun t => t*k⁻¹) e
  dsimp only at h
  rw [Rat.mul_assoc,Rat.mul_assoc,Rat.mul_inv_cancel _ v] at h;grind

theorem tinySum {L : List Row} {f : Row → Rat} (e : ∀ z∈L,tiny p (f z*x)) :
    tiny p (total L f*x) := by
  induction L with
  | nil => rw [nil];exact (tiny.zero _).change (by grind)
  | cons z L ih =>
    rw [List.forall_mem_cons] at e;rw [cons]
    exact (e.1.add (ih e.2)).change (by grind)

def deep (p : Nat) (F : Figure) := ∀ i,¬O p (F i).u
def solo (p : Nat) (F : Figure) :=
  ∀ i,¬O p (F i).u → O p (F (nxt i)).u ∧ O p (F (prev i)).u

theorem sumArea (g : Good p F) (m : mildFigure p F) (i : Axis) :
    O p (p*((F i).u*(F i).h+(F (nxt i)).u*(F (prev i)).u)) :=
  ((threeO p).add ((integer p p).mul (m i).sq)).change (by have := g.area i;grind)

theorem anyPole (l : Large p) (g : Good p F) (m : mildFigure p F) :
    ∃ i,¬O p (F i).u := by
  by_cases h : ∀ i,O p (F i).u
  · have e := (h .x).mul (((h (nxt .x)).add (h (prev .x))).change (g.span .x).symm)
    exact False.elim (l.three ((tiny.of ((e.add ((h _).mul (h _))).sub (m _).sq)).change (g.area .x)))
  exact Classical.not_forall.mp h

theorem third (l : Large p) (g : Good p F) (m : mildFigure p F) (i : Axis)
    (a : ¬O p (F (nxt i)).u) (b : ¬O p (F (prev i)).u) : ¬O p (F i).u := by
  intro c
  have x : ¬O p ((F (nxt i)).u+(F i).u) := fun h => a ((h.sub c).change (by grind))
  have y : ¬O p ((F (prev i)).u+(F i).u) := fun h => b ((h.sub c).change (by grind))
  apply higher l x y
  apply ((sumArea g m i).add ((integer p p).mul c.sq)).change
  rw [g.span];grind

theorem single (l : Large p) (g : Good p F) (m : mildFigure p F) (d : ¬deep p F) :
    solo p F := by
  have h := third l g m .x
  have k := third l g m .y
  have r := third l g m .z
  simp only [nxt,prev] at h k r
  have w : ¬(¬O p (F .x).u ∧ ¬O p (F .y).u ∧ ¬O p (F .z).u) := by
    intro e;apply d;intro j;cases j <;> grind
  intro j;cases j <;> simp only [nxt,prev] <;> grind

theorem high (l : Large p) (g : Good p F) (m : mildFigure p F) (d : deep p F) (i : Axis) :
    ¬O p (p*((F i).u*(F i).h)) := by
  intro e;apply higher l (d (nxt i)) (d (prev i))
  exact ((sumArea g m i).sub e).change (by grind)

def near (p : Nat) (s : Row) (r t : Rat) := tiny p ((t-r)*s.h⁻¹)
noncomputable def flag (p : Nat) (s : Row) (r t : Rat) : Rat := by
  classical exact if near p s r t then 1 else 0

theorem flagO (p : Nat) (s : Row) (r t : Rat) : O p (flag p s r t) := by
  unfold flag;split
  · exact oneO _
  exact O.zero _

theorem crossing (l : Large p) (u : slab p t) (e : ¬O p (p*(s.u*s.h)))
    (v : ¬tiny p (t.h*s.h⁻¹)) : tiny p (t.u*s.u⁻¹) := by
  have j : s.h≠0 := by intro q;apply e;rw [q];exact (O.zero _).change (by grind)
  have k : s.u≠0 := by intro q;apply e;rw [q];exact (O.zero _).change (by grind)
  apply ((l.smallInv e).mul ((threeO _).mul (cross l v j))).change
  apply mulCancel (Fork.nz e)
  calc
    _ = ((p:Rat)*(s.u*s.h))⁻¹*(p*(s.u*s.h))*(3*(s.h*t.h⁻¹)) := by grind
    _ = (p*t.u)*s.h := by rw [Rat.inv_mul_cancel _ (Fork.nz e),u.ident];grind
    _ = (s.u*s.u⁻¹)*((p*t.u)*s.h) := by rw [Rat.mul_inv_cancel _ k];grind
    _ = _ := by grind

theorem flagSlab (l : Large p) (u : slab p t) (e : ¬O p (p*(s.u*s.h))) (r : Rat) :
    tiny p (score (flag p s r) t*s.u⁻¹) := by
  have w : tiny p (t.h*s.h⁻¹) → (near p s r t.hi ↔ near p s r t.lo) := by
    intro h;unfold near;unfold Row.h at h ⊢
    exact ⟨fun a => (a.sub h).change (by grind),fun a => (a.add h).change (by grind)⟩
  unfold score;rw [u.1]
  by_cases a : tiny p (t.h*s.h⁻¹)
  · unfold flag;rw [w a];exact (tiny.zero _).change (by grind)
  exact ((crossing l u e a).mul ((flagO p s r t.hi).sub (flagO p s r t.lo))).change (by grind)
end Two20
