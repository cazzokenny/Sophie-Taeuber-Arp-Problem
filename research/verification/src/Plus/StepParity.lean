import Plus.StepPrimitive
open Poly
namespace Gaps05
set_option maxHeartbeats 1500000
variable {p q t : Nat} {i j x y z : Int}

theorem even (o : p%2=1) (e : Equations p i j t x y z)
    (a : 1≤i) (b : i≤2) (c : 1≤j) (d : j≤2) : 2∣t := by
  by_cases w : 2∣t
  · exact w
  exfalso
  have k : (p*(t:Int)^2)%2=1 := by
    have h := Zig.parity (t:Int)
    rw [Int.mul_emod,show (p:Int)%2=1 by omega,Int.one_mul];omega
  have f : y^2-x^2=6*i*(p*(t:Int)^2) := by rw [e.one];grind
  have g : z^2-y^2=6*j*(p*(t:Int)^2) := by rw [e.two];grind
  have u := Zig.parity x;have v := Zig.parity y;have l := Zig.parity z
  have m : i=2 := by
    by_cases h : i=1
    · rw [h] at f;omega
    omega
  have n : j=2 := by
    by_cases h : j=1
    · rw [h] at g;omega
    omega
  rw [m] at f;rw [n] at g
  have s := Zig.sq8 x
  have r := Zig.sq8 y
  have w1 := Zig.sq8 z
  obtain ⟨a1,h1⟩ := (show (2:Int)∣x by omega)
  obtain ⟨a2,h2⟩ := (show (2:Int)∣z by omega)
  have p1 : x^2=4*a1^2 := by rw [h1];grind
  have p2 : z^2=4*a2^2 := by rw [h2];grind
  have := Zig.parity a1;have := Zig.parity a2
  omega

theorem signed (hp : IsPrime p) {x y : Int} (h : (p:Int)∣y^2-x^2) :
    ∃ u : Int, u^2=y^2 ∧ (p:Int)∣u-x := by
  by_cases z : (p:Int)∣y-x
  · exact ⟨y,rfl,z⟩
  have g := Zig.remove hp z (b:=y+x) (Zig.viaD h (by grind))
  exact ⟨-y,by grind,Zig.viaD (Int.dvd_neg.mpr g) (by grind)⟩

theorem align (hp : IsPrime p) (e : Equations p i j t x y z) :
    ∃ v w : Int, Equations p i j t x v w ∧ (p:Int)∣v-x ∧ (p:Int)∣w-x := by
  obtain ⟨v,h,d⟩ := signed (x:=x) (y:=y) hp ⟨6*i*(t:Int)^2,by rw [e.one];grind⟩
  have a := e.one
  have b := e.two
  obtain ⟨w,g,k⟩ := signed (x:=x) (y:=z) hp ⟨6*(i+j)*(t:Int)^2,by grind⟩
  exact ⟨v,w,⟨by rw [h,a],by rw [g,h,b]⟩,d,k⟩

theorem primeFactor {n : Nat} (h : 1<n) : ∃ q, IsPrime q ∧ q∣n := by
  obtain ⟨q,⟨l,d⟩,g⟩ := Zig.minimum (P:=fun a => 1<a ∧ a∣n) ⟨n,h,Nat.dvd_refl _⟩
  exact ⟨q,⟨l,fun x i j k => g x j ⟨i,Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr k) d⟩⟩,d⟩

theorem coprimePair {a v k s u : Int} (primeP : IsPrime p) (h : a*v=6*k*p*s^2)
    (pos : 0<k) (b : k≤4) (o : ¬2∣u) (r : ¬3∣u) (e : u=a-v)
    (unit : ¬(p:Int)∣a) (primitive : ∀ q : Nat, IsPrime q → (q:Int)∣s → ¬(q:Int)∣u) :
    a.natAbs.Coprime v.natAbs := by
  have t := Nat.gcd_dvd_left a.natAbs v.natAbs
  have z := Nat.gcd_dvd_right a.natAbs v.natAbs
  have m := Nat.pos_of_dvd_of_pos t (show 0<a.natAbs by
    have : a≠0 := fun f => unit (f.symm ▸ Int.dvd_zero _)
    omega)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_cases ne : 1<Nat.gcd a.natAbs v.natAbs
  · obtain ⟨q,hq,g⟩ := primeFactor ne
    have da : (q:Int)∣a := Int.natAbs_dvd_natAbs.mp (Nat.dvd_trans g t)
    have dv : (q:Int)∣v := Int.natAbs_dvd_natAbs.mp (Nat.dvd_trans g z)
    have du : (q:Int)∣u := e.symm ▸ Int.dvd_sub da dv
    have f := hq.1
    have big : 4<q := by
      by_cases l : q=2
      · subst q;exact False.elim (o du)
      by_cases c : q=3
      · subst q;exact False.elim (r du)
      by_cases d : q=4
      · subst q;exact False.elim (hq.2 2 (by decide) (by decide) (by decide))
      omega
    have nn (d : Int) (l : 0<d) (u : d≤4) : ¬(q:Int)∣d := by
      intro h1;have := Int.le_of_dvd l h1;omega
    have np : ¬(q:Int)∣(p:Int) := by
      intro d
      have dl := Int.natCast_dvd_natCast.mp d
      have pp : 0<p := by have := primeP.1;omega
      have := Nat.le_of_dvd pp dl
      by_cases l : q=p
      · subst q;exact unit da
      exact primeP.2 _ f (by omega) (Nat.dvd_iff_mod_eq_zero.mp dl)
    have ds : (q:Int)∣2*(3*(k*(p*s^2))) := Zig.viaD
      (Int.dvd_mul_of_dvd_left (c:=v) da) (by rw [h];grind)
    have dv1 := Zig.remove hq np (Zig.remove hq (nn k pos b)
      (Zig.remove hq (nn 3 (by decide) (by decide))
      (Zig.remove hq (nn 2 (by decide) (by decide)) ds)))
    have l : ¬(q:Int)∣s := fun hs => primitive q hq hs du
    exact False.elim (Zig.noSq hq l dv1)
  omega
end Gaps05
