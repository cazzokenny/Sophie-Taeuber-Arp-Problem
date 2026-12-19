import Plus.CubicParity
open Poly Junction
namespace Three
set_option maxHeartbeats 3000000
theorem unit {R : Rat} (h : Admissible R) {a : Int} {b : Nat} (co : a.natAbs.Coprime b)
    (pos : 0<b)
    (eq : 2*(a:Rat)^2*(a-6*(b:Rat))=27*R*(b:Rat)^2*(a-3*(b:Rat))) : b=1 := by
  have ob := oddDen h co eq
  obtain ⟨q,e,k,fr,eqk⟩ := h.2
  have w : (b:Int)^2 ∣ ↑(q*(2^(e+1)):Nat)*a^4 := by
    refine ⟨k*(a-3*b)*(a+6*b)+36*↑(q*2^(e+1):Nat)*a^2,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,
      Rat.intCast_natCast,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,Rat.intCast_pow,
      Rat.pow_succ (2:Rat) e,←eqk]
    have u := congrArg (fun t : Rat => t*q*2^e*(a+6*(b:Rat))) eq
    dsimp only at u;grind
  have v := Int.natAbs_dvd_natAbs.mpr w
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at v
  have c : b.Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,ob];decide
  have u := ((co.symm.pow_left 2).pow_right 4).dvd_of_dvd_mul_right v
  have l := fr b (((c.pow_left 2).pow_right (e+1)).dvd_of_dvd_mul_right u)
  omega

def Eqn (R z : Rat) := 2*z^2*(z-6)=27*R*(z-3)
theorem integral {R z : Rat} (h : Admissible R) (eq : Eqn R z) : ∃ t : Int, z=t := by
  have g := z.num_divInt_den
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at g
  have s : z*z.den=z.num := (congrArg (fun t : Rat => t*z.den) g).symm.trans
    (Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr z.den_pos;grind))
  have q := unit h z.reduced z.den_pos (by
    rw [←s]
    unfold Eqn at eq
    have w := congrArg (fun t : Rat => t*(z.den:Rat)^3) eq
    dsimp only at w;grind)
  refine ⟨z.num,?_⟩
  rw [q] at s;simpa using s
#print axioms integral
end Three
