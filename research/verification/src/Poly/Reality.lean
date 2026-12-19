import Std
/-! The scalar part of Papers 08 and 10. No analytic library is needed.
Use any linearly ordered commutative ring. For a complex solution u + iv
write a_i and b_i for the squared norms of the deviations of u and v.
The global energy inequality is an explicit hypothesis. -/
open Std Lean.Grind
namespace Poly.Spectrum
variable {R : Type} [CommRing R] {ι : Type}
theorem perimeter (x y z d : R) :
    12 * (x*y + y*z + z*x - d^2) =
    ((y+z)+(x+z)+(x+y))^2 -
    (((y+z)+(x+z)-2*(x+y))^2 + 3*((y+z)-(x+z))^2 + 3*(2*d)^2) := by grind
theorem missing (d b e A : R) (h : A = d*b + b*e + e*d - d^2) :
    (b+d)*(e+d) = A + 2*d^2 := by rw [h]; grind

def total (f : ι → R) : List ι → R
 | [] => 0
 | i::l => f i + total f l
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem compare (f g : ι → R) (l : List ι)
    (h : ∀ i ∈ l, f i ≤ g i) : total f l ≤ total g l := by
  induction l with
  | nil => simp only [total]; grind
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    have hg := ih h.2
    have hi := h.1
    rw [total,total]; grind

theorem sharp (f g : ι → R) (l : List ι) (h : ∀ i ∈ l, f i ≤ g i)
    (s : total g l ≤ total f l) : ∀ i ∈ l, g i ≤ f i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at h ⊢
    have hg := compare f g l h.2
    have hi := h.1
    rw [total,total] at s
    exact ⟨by grind, ih h.2 (by grind)⟩

theorem kernel_zero (l : List ι) (u v a b : ι → R)
    (ha : ∀ i ∈ l, 0 ≤ a i) (hb : ∀ i ∈ l, 0 ≤ b i)
    (energy : total b l ≤ total (fun i => (v i)^2) l)
    (cs : ∀ i ∈ l, (u i*v i)^2 ≤ a i*b i)
    (gap : ∀ i ∈ l, b i ≤ (v i)^2 → a i < (u i)^2) :
    ∀ i ∈ l, v i = 0 := by
  have loc (i : ι) (hi : i ∈ l) (h : b i ≤ (v i)^2) : v i = 0 := by
    by_cases h0 : v i = 0
    · exact h0
    have g := OrderedRing.mul_lt_mul_of_pos_right (gap i hi h) (OrderedRing.sq_pos h0)
    have k := OrderedRing.mul_le_mul_of_nonneg_left h (ha i hi)
    have e : (u i*v i)^2 = (u i)^2*(v i)^2 := by grind
    have c := cs i hi
    rw [e] at c
    exact False.elim (by grind)
  have h : ∀ i ∈ l, (v i)^2 ≤ b i := by
    intro i hi
    by_cases k : b i ≤ (v i)^2
    · rw [loc i hi k]; have := hb i hi; grind
    · grind
  have all := sharp (fun i => (v i)^2) b l h energy
  exact fun i hi => loc i hi (all i hi)

theorem reality (l : List ι) (u v a b : ι → R)
    (ha : ∀ i ∈ l, 0 ≤ a i) (hb : ∀ i ∈ l, 0 ≤ b i)
    (energy : total b l ≤ total (fun i => (v i)^2) l)
    (imaginary_cs : ∀ i ∈ l, (u i*v i)^2 ≤ a i*b i)
    (positive : ∀ i ∈ l, 0 < (u i)^2 - (v i)^2 - a i + b i) :
    ∀ i ∈ l, v i = 0 := by
  apply kernel_zero l u v a b ha hb energy imaginary_cs
  intro i hi e
  have := positive i hi
  grind
#print axioms perimeter
#print axioms missing
#print axioms kernel_zero
#print axioms reality
abbrev Triple (K : Type) := K × K × K
def normD (x : Triple R) := x.1^2 + 3*x.2.1^2 + 3*x.2.2^2
def dotD (x y : Triple R) := x.1*y.1 + 3*x.2.1*y.2.1 + 3*x.2.2*y.2.2
theorem posD (x : Triple R) : 0 ≤ normD x := by
  have a := OrderedRing.sq_nonneg (a := x.1)
  have b := OrderedRing.sq_nonneg (a := x.2.1)
  have c := OrderedRing.sq_nonneg (a := x.2.2)
  unfold normD
  grind
theorem csD (x y : Triple R) : (dotD x y)^2 ≤ normD x * normD y := by
  have a := OrderedRing.sq_nonneg (a := x.1*y.2.1 - y.1*x.2.1)
  have b := OrderedRing.sq_nonneg (a := x.1*y.2.2 - y.1*x.2.2)
  have c := OrderedRing.sq_nonneg (a := x.2.1*y.2.2 - y.2.1*x.2.2)
  unfold normD dotD
  grind
/-- The projected area equations as their real and imaginary parts. -/
theorem total_reality (l : List ι) (u v q : ι → R) (X Y : ι → Triple R)
    (energy : total (fun i => normD (Y i)) l ≤ total (fun i => (v i)^2) l)
    (positive : ∀ i ∈ l, 0 < q i)
    (re : ∀ i ∈ l, (u i)^2 - (v i)^2 - normD (X i) + normD (Y i) = q i)
    (im : ∀ i ∈ l, u i * v i = dotD (X i) (Y i)) :
    ∀ i ∈ l, v i = 0 := by
  apply reality l u v (fun i => normD (X i)) (fun i => normD (Y i))
      (fun _ _ => posD _) (fun _ _ => posD _) energy
  · intro i hi; rw [im i hi]; exact csD _ _
  · intro i hi; rw [re i hi]; exact positive i hi
#print axioms total_reality
end Poly.Spectrum
