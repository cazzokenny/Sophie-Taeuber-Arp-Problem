import Plus.Step68Residues
import Plus.Pole
import Plus.More67Square
namespace Trace68
open Poly Contact Layer68
set_option maxHeartbeats 1500000
variable {a : Int} {D p m j : Nat} {r s : Rat}

theorem traceFactor (hp : IsPrime p) (b : 3<p)
    (e : (2*(D:Rat)-a)*(2*D+a)=3*p*s^2) :
    p∣(2*(D:Int)-a).natAbs*(2*(D:Int)+a).natAbs := by
  let x := (2*(D:Int)-a)*(2*(D:Int)+a)
  have f : (x:Rat)=3*p*s^2 := by
    unfold x;rw [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
      Rat.intCast_ofNat,Rat.intCast_natCast,e]
  have h : O p (p*s^2) := by
    have g : p.Coprime 3 := Junction.cop hp (by
      intro d;have := Nat.le_of_dvd (by decide : 0<3) d;omega)
    exact ⟨3,by decide,g,x,by rw [f];grind⟩
  have z : O p s := Classical.byContradiction fun k => noSquaredPole hp k h
  have u := small.integer (q:=p) (i:=x)
    ⟨(3:Rat)*s^2,((O.natural p 3).change (by rfl)).mul z.sq,by rw [f];grind⟩
  have t := Int.natAbs_dvd_natAbs.mpr u
  unfold x at t;rw [Int.natAbs_natCast,Int.natAbs_mul] at t;exact t

theorem denominator (hp : IsPrime p) (b : 3<p) (d : 0<D) (f : 0<m) (ne : s≠0)
    (norm : r^2+(3*p*m^2:Nat)*s^2=1) (e : 2*D*r=a) : p<4*D := by
  have h : (2*(D:Rat)-a)*(2*D+a)=3*p*(2*D*m*s)^2 := by
    rw [←e]
    simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at norm
    have t := congrArg (fun v : Rat => (2*D)^2*v) norm
    dsimp only at t;grind
  have x : 0<(p:Rat) := Rat.natCast_pos.mpr (by omega)
  have y := Rat.natCast_pos.mpr d;have z := Rat.natCast_pos.mpr f
  have g := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) y) z)
    (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) y) z)
  have k := Lean.Grind.OrderedRing.sq_pos ne
  have w : 0<3*(p:Rat)*(2*D*m*s)^2 := by
    have t := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<3) x) (Rat.mul_pos g k)
    grind
  have u : 0<2*(D:Int)-a ∧ 0<2*(D:Int)+a := by
    have q : 0<2*(D:Rat)-a ∧ 0<2*(D:Rat)+a := by
      have l : 0<(2*(D:Rat)-a)*(2*D+a) := h.symm ▸ w
      by_cases v : 0<2*(D:Rat)-a ∧ 0<2*(D:Rat)+a
      · exact v
      rcases (show (a:Rat)≤0 ∨ 0≤(a:Rat) from Rat.le_total) with n|n
      · have := Rat.mul_nonneg (show 0≤2*(D:Rat)-a by grind) (show 0≤ -(2*(D:Rat)+a) by grind)
        grind
      have := Rat.mul_nonneg (show 0≤ -(2*(D:Rat)-a) by grind) (show 0≤2*(D:Rat)+a by grind)
      grind
    constructor <;> apply Rat.intCast_lt_intCast.mp <;>
      simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,
        Rat.intCast_natCast] <;> grind
  rcases More67.splitPrime hp (traceFactor hp b h) with v|v
  · have := Nat.le_of_dvd (by omega) v;omega
  have := Nat.le_of_dvd (by omega) v;omega

def trace (a : Int) (D : Nat) : Nat → Int
  | 0 => 2
  | 1 => a
  | n+2 => a*trace a D (n+1)-(D:Int)^2*trace a D n

theorem residue (a : Int) (D n : Nat) :
    (D:Int)∣trace a D (n+1)-a^(n+1) := by
  induction n with
  | zero => rw [trace,Int.pow_one,Int.sub_self];exact Int.dvd_zero _
  | succ n ih =>
    obtain ⟨k,f⟩ := ih
    refine ⟨a*k-D*trace a D n,?_⟩
    rw [trace,Int.pow_succ a (n+1)]
    rw [show a*trace a D (n+1)-(D:Int)^2*trace a D n-a^(n+1)*a=
        a*(trace a D (n+1)-a^(n+1))-(D:Int)^2*trace a D n by grind,f];grind

theorem coprime (h : D.Coprime a.natAbs) (p : 0<j) :
    (D^j).Coprime (trace a D j).natAbs := by
  cases j with
  | zero => omega
  | succ n =>
    let k := D.gcd (trace a D (n+1)).natAbs
    have l : k∣D := Nat.gcd_dvd_left _ _
    have v : (k:Int)∣trace a D (n+1) :=
      Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact Nat.gcd_dvd_right _ _)
    have d : (k:Int)∣(D:Int) := Int.ofNat_dvd.mpr l
    have e := Int.dvd_sub v (Int.dvd_trans d (residue a D n))
    rw [show trace a D (n+1)-(trace a D (n+1)-a^(n+1))=a^(n+1) by grind] at e
    have q := Int.natAbs_dvd_natAbs.mpr e
    rw [Int.natAbs_natCast,Int.natAbs_pow] at q
    have t := Nat.dvd_gcd l q;rw [(h.pow_right _).gcd_eq_one] at t
    have u : k=1 := Nat.eq_one_of_dvd_one t
    exact Nat.Coprime.pow_left _ (Nat.coprime_iff_gcd_eq_one.mpr u)
end Trace68
