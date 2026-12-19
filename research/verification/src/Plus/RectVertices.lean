import Plus.RectSquare
import Plus.Separated
import Plus.GridDen
open Poly Contact
namespace Rect
set_option maxHeartbeats 900000
variable {q n k : Nat} {ts : List Box} {e : Box} {skip : Bool}
open Classical in
noncomputable def offGrid (q k : Nat) (x : Rat) : Rat := if O q (↑k*x) then 0 else x

theorem contribution (l : O q (↑k*e.w)) :
    O q (↑k*e.l) ↔ O q (↑k*e.r) :=
  O.shift (l.change (by unfold Box.w;grind))

theorem edgeTest (u : e.ok) (l : O q (↑k*e.w)) :
    cost (offGrid q k) e=0 ∧ O q (↑k*e.l) ∧ O q (↑k*e.r) ∨ cost (offGrid q k) e=1 := by
  have b := contribution l
  by_cases h : O q (↑k*e.l)
  · exact .inl ⟨by unfold cost offGrid;rw [if_pos h,if_pos (b.mp h)];grind,h,b.mp h⟩
  · apply Or.inr
    unfold cost offGrid
    rw [if_neg h,if_neg (fun z => h (b.mpr z))]
    exact Rat.mul_inv_cancel _ (Box.nz u)

theorem massZero {α : Type} (xs : List α) (f : α → Rat)
    (u : ∀ x∈xs, 0≤f x) :
    0≤total xs f ∧ (total xs f=0 → ∀ x∈xs, f x=0) := by
  induction xs with
  | nil => simp [nil];grind
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at u ⊢
    obtain ⟨a,b⟩ := ih u.2
    rw [cons]
    exact ⟨by grind,fun eq => ⟨by grind,b (by grind)⟩⟩

theorem Square.vertices (h : Square n ts) (p : IsPrime q)
    (s : skip=true → separate ts) (he : e∈ts) :
    O q (↑(allowance skip n)*e.l) ∧ O q (↑(allowance skip n)*e.r) := by
  let k := allowance skip n
  have unit (t : Box) (ht : t∈ts) : O q (↑k*t.w) :=
    h.flip.localDen (e:=t.flip) p (skip:=skip) (fun a => (s a).flip) (List.mem_map_of_mem ht)
  have zero : total ts (cost (offGrid q k))=0 := by
    have a : O q (↑k*0) := (O.zero q).change (by grind)
    have b : O q (↑k*1) := (O.natural q k).change (by grind)
    rw [h.flux];unfold offGrid;rw [if_pos a,if_pos b];grind
  have f := (massZero ts (cost (offGrid q k)) (by
    intro x hx
    have := edgeTest (h.correct _ hx) (unit _ hx)
    grind)).2 zero e he
  rcases edgeTest (h.correct _ he) (unit _ he) with ⟨_,g⟩|t
  · exact g
  · grind

theorem allPrimes {x : Rat} (u : 0≤x) (h : ∀ q,IsPrime q → O q (↑k*x)) :
    x.den ∣ k := by
  apply Screen.den.mp
  have t : 0≤↑k*x := Rat.mul_nonneg Rat.natCast_nonneg u
  by_cases g : 0<↑k*x
  · obtain ⟨j,b⟩ := Thin.whole g h
    refine ⟨(j:Int),?_⟩
    rw [Rat.mul_comm,b,Rat.intCast_natCast]
  exact ⟨0,by rw [Rat.intCast_zero];grind⟩

def endpoints (k : Nat) (e : Box) :=
  e.l.den∣k ∧ e.r.den∣k ∧ e.b.den∣k ∧ e.t.den∣k

theorem Square.grid (h : Square n ts) (s : skip=true → separate ts) (he : e∈ts) :
    endpoints (allowance skip n) e := by
  have w := h.correct _ he
  unfold Box.ok at w
  have r (q) (p : IsPrime q) := h.vertices p s he
  have v (q) (p : IsPrime q) := h.flip.vertices p (skip:=skip) (fun l => (s l).flip)
    (e:=e.flip) (List.mem_map_of_mem he)
  exact ⟨allPrimes (by grind) (fun q p => (r q p).1),allPrimes (by grind) (fun q p => (r q p).2),
    allPrimes (by grind) (fun q p => (v q p).1),allPrimes (by grind) (fun q p => (v q p).2)⟩

/-- Study 18, Theorem C. Relative coordinates may be in a skew frame.
Distinct ordered dimensions suffice, even without excluding swapped pairs. -/
theorem theoremC (h : Square n ts) :
    (∀ e∈ts, endpoints (fact n) e) ∧
    (separate ts → ∀ e∈ts, endpoints (fact n/2) e) :=
  ⟨fun _ he => h.grid (skip:=false) (by simp) he,
   fun v _ he => h.grid (skip:=true) (fun _ => v) he⟩
#print axioms theoremC
end Rect
