import Plus.NestedLow
open Poly Peel
namespace Junction
set_option maxHeartbeats 1200000
variable {p i j m : Nat} {x y : Rat}
theorem high (hp : IsPrime p) (ma : 0<m) (mb : 3*m<p) (yy : (p:Rat)<y)
    (bound : y<2*p-3*m)
    (f : 6*j*(p:Rat)=2*p*x*y-(y-p)^2)
    (g : 6*i*(p:Rat)=2*(2*p-3*m-y)*(p-y+p*x)) : False := by
  have a := congrArg (fun t : Rat => t*y) g
  have b := congrArg (fun t : Rat => t*(2*p-3*m-y)) f
  dsimp only at a b
  obtain ⟨l,e,d⟩ := monic (x:=y) hp (by have := Rat.natCast_pos.mpr (by omega : 0<p);grind)
    (2*p-3*m) (p+6*(i+j)) (-(2*p-3*m)*(p+6*j))
    (by simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_neg,Rat.intCast_add,
        Rat.intCast_natCast,Rat.intCast_ofNat];grind)
  subst y
  have hl := Rat.natCast_lt_natCast.mp yy
  have lh : l+3*m<2*p := Rat.natCast_lt_natCast.mp (by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat];grind)
  rcases d with d|d
  · have w : (p:Int)∣(l:Int) := by simpa using (Int.ofNat_dvd.mpr d)
    have := multiples (by omega) (by omega) w;omega
  · have := multiples (by omega) (by omega) d;omega

theorem middle (hp : IsPrime p) (ma : 0<m) (mb : 3*m<p)
    (hx : 0<x) (xx : x<1)
    (f : 3*j=x*p)
    (g : 6*i*(p:Rat)=2*(2*p-3*m-p)*(p-p+p*x)) : False := by
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have u := Rat.mul_pos hx P
  have v := Rat.mul_lt_mul_of_pos_right xx P
  have a : 0<j := by
    by_cases z : j=0
    · rw [z] at f;simp at f;grind
    omega
  have b : 3*j<p := Rat.natCast_lt_natCast.mp (by
    simp only [Rat.natCast_mul,Rat.natCast_ofNat];grind)
  have e : i*p=(p-3*m:Rat)*j := by
    have k := congrArg (fun t : Rat => t*(p-3*m)) f;dsimp only at k;grind
  have d : p∣(3*m)*j := by
    have t : p*j=i*p+3*m*j := Rat.natCast_inj.mp (by
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat];grind)
    rw [show 3*m*j=p*j-i*p by omega];exact Nat.dvd_sub (Nat.dvd_mul_right p j) (Nat.dvd_mul_left p i)
  exact nondiv (by omega) mb ((cop hp (nondiv a (by omega : j<p))).dvd_of_dvd_mul_right d)
end Junction
