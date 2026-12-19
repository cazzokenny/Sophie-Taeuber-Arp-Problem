import Plus.GridDen
open Poly
namespace Screen
set_option maxHeartbeats 1600000
abbrev Weights := List (Row × Bool × Nat)
structure Probe where
  i : Nat
  rest : List Nat
  lower : Weights
  upper : Weights

def Probe.interval (P : Probe) (x : Rat) := grid x ∧
  0≤(coeffs P.lower).1.test P.i P.rest x ∧
  0≤(coeffs P.upper).1.test P.i P.rest x
def Probe.valid (P : Probe) (I : List Nat) (u : Nat → Rat) := I.Perm (P.i::P.rest) ∧
  ∀ t∈(P.lower++P.upper), t.1.holds I u t.2.1

variable {s : Nat} {ps : List Box} {u : Nat → Rat} {I : List Nat} {P : Probe}
structure System (s : Nat) (ps : List Box) (I : List Nat) (u : Nat → Rat) : Prop where
  d : Dissection s 9 ps
  length : s≤504
  free : Boxed I u
  points : ∀ i∈I, lattice s (u i)

theorem projection (h : System s ps I u) (v : P.valid I u) : P.interval (u P.i) := by
  obtain ⟨p,q⟩ := v
  rw [List.forall_mem_append] at q
  have r : P.i∈I := p.mem_iff.mpr (by simp)
  have f := h.free P.i r
  have l := h.d.side
  exact ⟨onGrid (side h.d) (by omega) h.length f.1 f.2 (h.points _ r),
    coordinate (combine q.1) h.free p,coordinate (combine q.2) h.free p⟩

theorem empty (h : System s ps I u) (v : P.valid I u)
    (e : ∀ x, ¬P.interval x) : False := e _ (projection h v)

def forced (I : List Nat) (u : Nat → Rat) (p : Probe × Rat) :=
  p.1.valid I u ∧ ∀ x, p.1.interval x → x=p.2

def modulus : List (Probe × Rat) → Nat
  | [] => 3
  | p::xs => Nat.lcm p.2.den (modulus xs)

theorem allFixed {l : List (Probe × Rat)} (h : System s ps I u)
    (e : ∀ p∈l, forced I u p) :
    (∀ p∈l, u p.1.i=p.2) ∧ modulus l∣s ∧ modulus l≤504 := by
  have first (p : Probe × Rat) (f : p∈l) : u p.1.i=p.2 := (e p f).2 _ (projection h (e p f).1)
  have d : modulus l∣s := by
    induction l with
    | nil => exact side h.d
    | cons p l ih =>
      simp only [List.forall_mem_cons] at e first
      have j : p.1.i∈I := e.1.1.1.mem_iff.mpr (by simp)
      rw [modulus,←first.1]
      exact Nat.lcm_dvd (den.mp (h.points _ j)) (ih e.2 first.2)
  have k := h.d.side
  exact ⟨first,d,Nat.le_trans (Nat.le_of_dvd (by omega) d) h.length⟩
#print axioms empty
#print axioms allFixed
end Screen
