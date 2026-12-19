import Std
open Std Lean.Grind
namespace Arms
-- A Bezout witness for a reduced fraction is an input.
theorem junctionDenominator (a b p i j u v : Int)
    (h : p*(b-a)*(6*b^2-2*a*b-a^2)=12*i*b^3+6*j*b^2*(b-a))
    (w : a^2*(a+b)*u+b^2*v=1) : b^2 ∣ p := by
  let k := 12*i*b+6*j*(b-a)-p*(6*b-8*a)
  have f : p*(a^2*(a+b))=b^2*k := by dsimp [k]; grind
  refine ⟨k*u+p*v, ?_⟩
  calc
   p = p*(a^2*(a+b)*u+b^2*v) := by rw [w];simp
   _ = (p*(a^2*(a+b)))*u+b^2*(p*v) := by grind
   _ = _ := by rw [f]; grind
theorem noOffset (a b p : Int) (pos : 0 ≤ a) (h : a < b)
    (sq : ∀ d : Int, 1 < d → ¬d^2 ∣ p) (d : b^2 ∣ p) : a=0 := by
  by_cases k : 1 < b
  · exact False.elim (sq b k d)
  omega
theorem cutBudget (b l r e : Nat) (h : b=l+r+e) (u : l≥2) (v : r≥2) :
    4 ≤ b ∧ (b=4 → l=2 ∧ r=2 ∧ e=0) := by omega
theorem primePowerParity (a b : Nat) : 2*a ≠ 1+2*b := by omega
def factorial (n : Nat) : Nat := ((List.range n).map (·+1)).foldl (·*·) 1
def vTwo (n d : Nat) : Prop := n % (2^d) = 0 ∧ n % (2^(d+1)) ≠ 0
instance decV (n d : Nat) : Decidable (vTwo n d) := by unfold vTwo;infer_instance
theorem factorialTest : vTwo (factorial 137) 134 ∧ vTwo (factorial 138) 135 ∧
    vTwo (factorial 137/2) 133 ∧ vTwo (factorial 138/2) 134 := by decide +kernel
theorem exceptionalCount (p x t : Int) (hp : 137 < p) (lx : 0≤x) (hx : x≤137)
    (g : x = 136+p*t) : x=136 := by
  have k : t=0 := by
    by_cases s : 0 < t
    · have u := Int.mul_le_mul_of_nonneg_left (show 1≤t by omega) (show 0≤p by omega)
      omega
    by_cases s' : t<0
    · have u := Int.mul_le_mul_of_nonneg_left (show t≤ -1 by omega) (show 0≤p by omega)
      omega
    omega
  rw [g,k];simp
-- The moment differences have been cleared by the common positive scale D.
theorem oneException (x y z D i j : Int) (a : 0<x) (b : 0<y) (c : 0<z)
    (s : x+y+z=D) (e : x-y=i*D) (f : y-z=j*D) : x=y ∧ y=z := by
  have aux : ∀ n u : Int, -D<u → u<D → u=n*D → u=0 := by
    intro n u g h w
    have dp : 0 ≤ D := by omega
    by_cases t : 0<n
    · have m := Int.mul_le_mul_of_nonneg_right (show 1≤n by omega) dp;omega
    by_cases t' : n<0
    · have m := Int.mul_le_mul_of_nonneg_right (show n≤ -1 by omega) dp;omega
    have l : n=0 := by omega
    rw [w,l];simp
  have h := aux i (x-y) (by omega) (by omega) e
  have g := aux j (y-z) (by omega) (by omega) f
  omega
theorem fixedCore :
   79*1872*575=3*23*1975*624 ∧ 79*1872<78*1975 ∧ 575<624 ∧
   75^2>2*9*79 := by decide +kernel
variable {R : Type} [CommRing R]
theorem scale (k p r : R) :
    p*(48*k*r)^2=24*k^2*(2*(48*p*r^2)) := by grind
theorem truncation (x y z c : R) :
    (2*x+c)*(2*y+c)+(2*y+c)*(2*z+c)+(2*z+c)*(2*x+c)-c^2 =
    2*(2*(x*y+y*z+z*x)+2*c*(x+y+z)+c^2) := by grind
theorem twoExceptions (u v : R) (h : u+v=0) : v= -u ∧ v^2=u^2 := by grind
theorem propagation (p m c : R) (h : p*(1-c)=3*m) :
    p*((1+c)^2-c^2)+2*3*m=3*p := by grind
theorem matchedDescendants (h a b z : R) (nz : ∀ x : R, (2*h)*x=0 → x=0)
    (a₁ : h*(2*a-h)=z) (b₁ : h*(2*b-h)=z) : a=b := by
  have t := nz (a-b) (by grind)
  grind
#print axioms junctionDenominator
#print axioms noOffset
#print axioms cutBudget
#print axioms primePowerParity
#print axioms factorialTest
#print axioms exceptionalCount
#print axioms oneException
#print axioms fixedCore
#print axioms scale
#print axioms truncation
#print axioms twoExceptions
#print axioms propagation
#print axioms matchedDescendants
end Arms
