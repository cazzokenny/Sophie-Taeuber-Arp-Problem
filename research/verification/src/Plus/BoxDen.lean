import Plus.DoublePrime
open Poly Junction
namespace Trap
set_option maxHeartbeats 1500000

theorem castSub {a b : Nat} (l : a≤b) : (↑(b-a:Nat):Rat)=b-a := by
  have y := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel l)
  dsimp only at y;rw [Rat.natCast_add] at y;grind

theorem denominator {x : Rat} {k m : Nat} {i j : Int}
    (l : 0<x) (r : x<m) (f : Free k)
    (h : (k:Rat)*x^2*(m-x)=i*x+j) :
    ∃ a : Nat, 0<a ∧ a<m ∧ x=a := by
  obtain ⟨a,b,z,g,e⟩ := reduced (show 0≤x by grind)
  have ab : a<m*b := Rat.natCast_lt_natCast.mp (by
    rw [←e,Rat.natCast_mul];exact Rat.mul_lt_mul_of_pos_right r (Rat.natCast_pos.mpr z))
  have w : (m*b-a).Coprime b := by
    let d := (m*b-a).gcd b
    have t : d∣b := Nat.gcd_dvd_right _ _
    have y : d∣m*b-a := Nat.gcd_dvd_left _ _
    have q : d∣m*b := Nat.dvd_trans t (Nat.dvd_mul_left b m)
    have u : d∣a := by
      have := Nat.dvd_sub q y
      rw [show m*b-(m*b-a)=a by omega] at this
      exact this
    have := Nat.dvd_gcd u t
    rw [g] at this
    exact Nat.eq_one_of_dvd_one this
  have t : (b:Int)^2 ∣ (k:Int)*(↑(a^2*(m*b-a):Nat):Int) := by
    refine ⟨i*a+j*b,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_pow,Rat.intCast_natCast,
      Rat.natCast_mul,castSub (Nat.le_of_lt ab),Rat.natCast_pow,←e]
    have E := congrArg (fun t : Rat => t*(b:Rat)^3) h;dsimp only at E;grind
  have v := Int.natAbs_dvd_natAbs.mpr t
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at v
  have b1 := f _ ((((g.pow_left 2).mul_left w).symm.pow_left 2).dvd_of_dvd_mul_right v)
  rw [show b=1 by omega] at ab e
  have u : x=(a:Rat) := by simpa using e
  exact ⟨a,Rat.natCast_pos.mp (by rw [←u];exact l),by simpa using ab,u⟩

theorem primeUnit {p a : Nat} (hp : IsPrime p) (l : 0<a) (r : a<p) : p.Coprime a :=
  cop hp (fun h => Nat.not_le_of_gt r (Nat.le_of_dvd l h))

theorem cubic {x : Rat} {p m i j : Nat} (hp : IsPrime p) (lp : 11≤p)
    (s : m<p) (l : 0<x) (r : x<m)
    (h : 3*x^2*(m-x)=2*p*(j*m-((i:Rat)+j)*x)) : False := by
  obtain ⟨a,la,ra,y⟩ := denominator (k:=3) (i:=-2*p*(i+j:Int)) (j:=2*p*j*m)
    l r (primeFree (by constructor;decide;intro a h k;rw [show a=2 by omega];decide)) (by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_natCast,
        Rat.intCast_ofNat,Rat.natCast_ofNat];grind)
  have z : (p:Int)∣↑(3*a^2*(m-a):Nat) := by
    refine ⟨2*((j:Int)*m-(i+j:Int)*a),?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_sub,
      Rat.intCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,
      castSub (Nat.le_of_lt ra),←y];grind
  have t := ((primeUnit hp (by decide : 0<3) (by omega)).mul_right
    ((primeUnit hp la (by omega)).pow_right 2)).mul_right
      (primeUnit hp (show 0<m-a by omega) (by omega))
  have g := t.dvd_of_dvd_mul_left (by rw [Nat.mul_one];exact Int.natCast_dvd_natCast.mp z :
    p ∣ 3*a^2*(m-a)*1)
  have := Nat.eq_one_of_dvd_one g
  omega
#print axioms cubic
end Trap
