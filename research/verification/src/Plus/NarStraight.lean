import Plus.NarBase
open Poly Trap
namespace Narrow
set_option maxHeartbeats 2200000
variable {p m n i j : Nat} {r z s t u : Rat}

def Long (p m n : Nat) (r : Rat) := 2*p*m*r=(m:Rat)^2+6*p*n
def Width (p m : Nat) (u : Rat) := p*u=(m:Rat)

theorem noBase (hp : IsPrime p) (lp : 11≤p) (w : m<p) (ev : 2∣m)
    (a : 0<i) (b : i<n) (v : 3*n<m)
    (h : Long p m n r) (l : 0<z) (e : p*(r^2-z^2)=6*(i:Rat)) : False := by
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have g := Rat.natCast_pos.mpr (show 0<m by omega)
  have k := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) P) g) l
  unfold Long at h
  obtain ⟨q,F⟩ := positiveRoot k (((m:Int)^2+6*p*n)^2-24*p*i*m^2) (by
    simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
      Rat.intCast_ofNat,Rat.intCast_natCast,←h]
    have y := congrArg (fun x : Rat => 4*p*(m:Rat)^2*x) e
    dsimp only at y;grind)
  exact square (n:=m) (k:=n) (i:=i) hp lp (by omega) (by omega) (by omega) (by omega)
    (by omega) q (by rw [Int.add_comm];grind)

theorem straight (hp : IsPrime p) (w : m<p) (W : Width p m u)
    (l : 0<s) (r : s<u) (a : p*(u-s)*t=3*(i:Rat)) (b : p*s*(s+2*t)=6*(j:Rat)) : False := by
  have e := sectors a b
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have L := Rat.mul_pos P l
  have R := Rat.mul_lt_mul_of_pos_left r P
  unfold Width at W
  rw [W] at R
  have A := congrArg (fun z : Rat => p*(p*z)) e
  dsimp only at A
  have h : (p*s)^2*(m-p*s)=6*p*(j*m-((i:Rat)+j)*(p*s)) := by
    rw [←W];grind
  obtain ⟨x,la,ra,y⟩ := denominator (k:=1) (i:=-6*p*(i+j:Int)) (j:=6*p*j*m)
    L R (by intro q d;have := Nat.le_of_dvd (by decide : 0<1) d;rw [Nat.pow_two] at this
            by_cases t : 2≤q
            · have := Nat.mul_le_mul t t;omega
            omega) (by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_natCast,
        Rat.intCast_ofNat,Rat.natCast_ofNat];grind)
  have z : (p:Int)∣↑(x^2*(m-x):Nat) := by
    refine ⟨6*((j:Int)*m-(i+j:Int)*x),?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_sub,
      Rat.intCast_add,Rat.natCast_mul,Rat.natCast_pow,
      Trap.castSub (Nat.le_of_lt ra),←y];grind
  have v := ((primeUnit hp la (by omega)).pow_right 2).mul_right
      (primeUnit hp (show 0<m-x by omega) (by omega))
  have := v.gcd_eq_one
  rw [Nat.gcd_eq_left (Int.natCast_dvd_natCast.mp z)] at this
  have := hp.1;omega
end Narrow
