import Plus.MapRigidity
open Mixed Poly.Spectrum
namespace Screen
set_option maxHeartbeats 1400000
/-- A row with integer coefficients, independent of the number of free
variables. Evaluate it on exactly the specified coordinate list. -/
structure Row where
  c : Int
  a : Nat → Int
def Row.eval (r : Row) (I : List Nat) (u : Nat → Rat) :=
  (r.c:Rat)+total (fun j => r.a j*u j) I
def Row.add (r s : Row) (k : Nat) : Row :=
  ⟨r.c+k*s.c,fun j => r.a j+k*s.a j⟩
def Row.holds (r : Row) (I : List Nat) (u : Nat → Rat) (strict : Bool) :=
  0≤r.eval I u ∧ (strict=true → 0<r.eval I u)
def Row.bound (r : Row) (I : List Nat) :=
  r.c+total (fun j => (r.a j).natAbs : Nat → Int) I
def Row.test (r : Row) (i : Nat) (others : List Nat) (x : Rat) :=
  r.bound others*(x.den:Int)+r.a i*x.num

variable {r s : Row} {I J : List Nat} {u : Nat → Rat} {i k : Nat} {b d : Bool}
theorem linear (r s : Row) (k : Nat) (u : Nat → Rat) (I : List Nat) :
    (r.add s k).eval I u = r.eval I u+k*s.eval I u := by
  induction I with
  | nil => simp only [Row.eval,Row.add,total,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast];grind
  | cons i I ih =>
    simp only [Row.eval,Row.add,total,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast] at *;grind

theorem add (h : r.holds I u b) (g : s.holds I u d) (k : Nat) :
    (r.add s k).holds I u (b || (decide (0<k) && d)) := by
  obtain ⟨m,n⟩ := h; obtain ⟨p,q⟩ := g
  unfold Row.holds
  rw [linear]
  have v := Rat.mul_nonneg (show 0≤(k:Rat) from Rat.natCast_nonneg) p
  refine ⟨by grind,?_⟩
  simp;intro l
  rcases l with z|⟨z,w⟩
  · have := n z;grind
  have := Rat.mul_pos (Rat.natCast_pos.mpr z) (q w);grind

def coeffs (l : List (Row × Bool × Nat)) : Row × Bool :=
  match l with
  | [] => (⟨0,fun _ => 0⟩,false)
  | (s,d,k)::xs => ((coeffs xs).1.add s k,(coeffs xs).2 || (decide (0<k) && d))

theorem combine {l : List (Row × Bool × Nat)} (h : ∀ t∈l, t.1.holds I u t.2.1) :
    (coeffs l).1.holds I u (coeffs l).2 := by
  induction l with
  | nil =>
    clear h
    have w : total (fun _ : Nat => (0:Rat)) I=0 := by
      induction I with
      | nil => rfl
      | cons _ _ ih => rw [total,ih];grind
    simp [coeffs,Row.holds,Row.eval,w];grind
  | cons t l ih =>
    rcases t with ⟨s,d,k⟩
    rw [List.forall_mem_cons] at h
    exact add (ih h.2) h.1 k

def Boxed (I : List Nat) (u : Nat → Rat) := ∀ i∈I, -1<u i ∧ u i<1

theorem variableBound {x : Rat} {a : Int} (l : -1<x) (h : x<1) :
    (a:Rat)*x≤(a.natAbs:Rat) ∧ (a≠0 → (a:Rat)*x<(a.natAbs:Rat)) := by
  by_cases v : a=0
  · subst a;simp;decide
  by_cases j : 0<a
  · have q := Rat.mul_lt_mul_of_pos_left h (Rat.intCast_lt_intCast.mpr (show (0:Int)<a from j))
    rw [show (a.natAbs:Rat)=(a:Rat) by rw [←Rat.intCast_natCast];exact Rat.intCast_inj.mpr (by omega)]
    simp at q;grind
  have q := Rat.mul_lt_mul_of_pos_left l (Rat.intCast_lt_intCast.mpr (show (0:Int)< -a by omega))
  rw [show (a.natAbs:Rat)= -(a:Rat) by
    rw [←Rat.intCast_natCast,←Rat.intCast_neg];exact Rat.intCast_inj.mpr (by omega)]
  simp at q;grind
end Screen
