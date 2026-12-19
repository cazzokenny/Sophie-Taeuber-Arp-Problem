import Plus.Prime
open Poly
namespace Junction
set_option maxHeartbeats 1400000
def Free (k : Nat) := ∀ b : Nat, b^2 ∣ k → b≤1
theorem primeFree {p : Nat} (h : IsPrime p) : Free p := by
  intro b t
  by_cases e : 1<b
  · have u := Nat.le_of_dvd (show 0<p by have := h.1;omega) t
    rw [Nat.pow_two] at u t
    have l := Nat.mul_lt_mul_of_pos_left e (show 0<b by omega)
    rw [Nat.mul_one] at l
    exact False.elim (h.2 b e (by omega) (Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_mul_right b b) t)))
  omega

theorem reduced {x : Rat} (h : 0≤x) :
    ∃ a b : Nat, 0<b ∧ a.Coprime b ∧ x*b=a := by
  refine ⟨x.num.natAbs,x.den,x.den_pos,x.reduced,?_⟩
  have g := x.num_divInt_den
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at g
  have w := congrArg (fun t : Int => (t:Rat)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h))
  dsimp only at w;rw [Rat.intCast_natCast] at w
  have e := congrArg (fun y : Rat => y*x.den) g
  dsimp only at e
  rw [Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr x.den_pos;grind)] at e
  exact e.symm.trans w.symm

theorem squareDen {x : Rat} {k : Nat} {i : Int} (p : 0≤x) (h : (k:Rat)*x^2=i) :
    ∃ a b : Nat, 0<b ∧ b^2∣k ∧ x*b=a := by
  obtain ⟨a,b,z,g,j⟩ := reduced p
  refine ⟨a,b,z,?_,j⟩
  have t : (b:Int)^2 ∣ (k:Int)*(a:Int)^2 := by
    refine ⟨i,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,←j,←h];grind
  have v := Int.natAbs_dvd_natAbs.mpr t
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at v
  exact ((g.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right v

theorem cubicDen {x : Rat} {k : Nat} {i j : Int} (p : 0≤x)
    (h : (k:Rat)*(x^3+x^2)=i*x+j) :
    ∃ a b : Nat, 0<b ∧ b^2∣k ∧ x*b=a := by
  obtain ⟨a,b,z,g,l⟩ := reduced p
  refine ⟨a,b,z,?_,l⟩
  have t : (b:Int)^2 ∣ (k:Int)*(↑(a^2*(a+b):Nat):Int) := by
    refine ⟨i*a+j*b,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_pow,Rat.intCast_natCast,
      Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,←l]
    have e := congrArg (fun t : Rat => t*(b:Rat)^3) h;dsimp only at e;grind
  have v := Int.natAbs_dvd_natAbs.mpr t
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at v
  have w : (a+b).Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_add_self_right]
    exact g.symm
  exact (((g.pow_left 2).mul_left w).symm.pow_left 2).dvd_of_dvd_mul_right v

theorem offset {x : Rat} {k : Nat} (f : Free k) (l : 0≤x) (u : x<1)
    (i j : Int) (h : (k:Rat)*(x^3+x^2)=i*x+j) : x=0 := by
  obtain ⟨a,b,p,q,e⟩ := cubicDen l h
  have := f b q
  rw [show b=1 by omega] at e
  have y : x=(a:Rat) := by simpa using e
  have z : a<1 := Rat.natCast_lt_natCast.mp (by rw [←y];exact u)
  rw [y,show a=0 by omega];simp

theorem central {x : Rat} {k : Nat} (f : Free k) (l : 0<x) (u : x≤1)
    (i : Int) (h : (k:Rat)*x*(2+x)=i) : x=1 := by
  have y : (k:Rat)*(1+x)^2=↑(i+k:Int) := by
    rw [Rat.intCast_add,Rat.intCast_natCast,←h];grind
  obtain ⟨a,b,p,q,e⟩ := squareDen (x:=1+x) (by grind) y
  have := f b q
  rw [show b=1 by omega] at e
  have z : 1+x=(a:Rat) := by simpa using e
  have t : 1<a := Rat.natCast_lt_natCast.mp (by rw [←z];simp;grind)
  have v : a≤2 := Rat.natCast_le_natCast.mp (by rw [←z];simp;grind)
  rw [show a=2 by omega] at z
  simp at z;grind
#print axioms offset
#print axioms central
end Junction
