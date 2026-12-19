import Plus.SmallCuts
open Std Lean.Grind
namespace Few
set_option maxHeartbeats 3500000
def P7 {K : Type} [CommRing K] (x y : K) :=
  192*x^7-704*x^6*y-512*x^5*y^2+2032*x^4*y^3+336*x^3*y^4-1092*x^2*y^5+342*x*y^6-27*y^7
def P8 {K : Type} [CommRing K] (x y : K) :=
  5376*x^8-20480*x^7*y-6912*x^6*y^2+46080*x^5*y^3-1440*x^4*y^4-
    25344*x^3*y^5+4752*x^2*y^6+1728*x*y^7-243*y^8

def M (a b : Int) := a%13=b%13
variable {a b x y : Int}
theorem M.refl (a : Int) : M a a := rfl
theorem M.res (a : Int) : M a (a%13) := (Int.emod_emod _ _).symm
theorem M.add (p : M a b) (q : M x y) : M (a+x) (b+y) := by
  unfold M at *;rw [Int.add_emod,Int.add_emod b,p,q]
theorem M.sub (p : M a b) (q : M x y) : M (a-x) (b-y) := by
  unfold M at *;rw [Int.sub_emod,Int.sub_emod b,p,q]
theorem M.mul (p : M a b) (q : M x y) : M (a*x) (b*y) := by
  unfold M at *;rw [Int.mul_emod,Int.mul_emod b,p,q]
theorem M.pow (n : Nat) (p : M a b) : M (a^n) (b^n) := by
  induction n with
  | zero => simp [M]
  | succ n ih => rw [Int.pow_succ,Int.pow_succ];exact ih.mul p

theorem both (p : M a b) (q : M x y) : M (P7 a x) (P7 b y) ∧ M (P8 a x) (P8 b y) := by
  unfold P7 P8;constructor
  all_goals
    repeat' first | exact p | exact q | apply M.refl | apply M.sub | apply M.add | apply M.mul | apply M.pow

theorem table : ∀ i j : Fin 13, i.val≠0 ∨ j.val≠0 →
    P7 (i.val:Int) j.val%13≠0 ∧ P8 (i.val:Int) j.val%13≠0 := by decide +kernel

theorem modular {a b : Nat} (u : a.Coprime b) :
    P7 (a:Int) b≠0 ∧ P8 (a:Int) b≠0 := by
  have z : a%13≠0 ∨ b%13≠0 := by
    by_cases t : a%13=0
    · right;intro e
      have v := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr t) (Nat.dvd_iff_mod_eq_zero.mpr e)
      rw [u] at v;omega
    exact .inl t
  have w := table ⟨a%13,by omega⟩ ⟨b%13,by omega⟩ z
  have g := both (M.res a) (M.res b)
  simp only [M] at g
  simp only [Int.natCast_emod] at w;grind
#print axioms modular
end Few
