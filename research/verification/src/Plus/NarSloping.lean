import Plus.NarExit
open Poly
namespace Narrow
set_option maxHeartbeats 2100000
variable {p m n i j : Nat} {r s t u : Rat}

theorem scaled {U V : Rat} (hp : IsPrime p) (lp : 11≤p) (w : m<p)
    (N : 3*n<m) (I : 0<i) (J : 0<j) (S : j<n)
    (l : 0<U) (r : U<V) (u : V<(m:Rat)^2)
    (a : U*(6*p*n+(m:Rat)^2-2*V+U)=6*i*p*(m:Rat)^2)
    (b : V^2-U^2=6*j*p*(m:Rat)^2) : False := by
  obtain ⟨X,Y,h,k⟩ := Trap.integralPair (X:=V+U) (Y:=V-U) (c:=6*p*n+(m:Int)^2)
      (a:=24*i*p*(m:Int)^2) (b:=6*j*p*(m:Int)^2) (by grind) (by grind)
      (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow];grind)
      (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
        Rat.intCast_add];grind)
  have e : X*Y=18*(j:Int)*p*m^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,←h,←k];grind
  have f : (3*X-Y)*(12*p*n+2*(m:Int)^2-X-Y)=72*i*p*m^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
      Rat.intCast_add,Rat.intCast_sub,←h,←k];grind
  have L : 0<X ∧ 0<Y ∧ Y<3*X ∧ 3*X+Y<6*(m:Int)^2 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      apply Rat.intCast_lt_intCast.mp
      simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
        Rat.intCast_add,←h,←k];grind
  exact exit hp lp (by omega) (by omega) (by omega) (by omega) (by omega)
    L.1 L.2.1 L.2.2.1 L.2.2.2 e f

/-- q is the width of the horizontal section at the junction, when
    its right endpoint is on the sloping boundary. -/
theorem sloping {q : Rat} (hp : IsPrime p) (lp : 11≤p) (w : m<p)
    (N : 3*n<m) (I : 0<i) (J : 0<j) (S : j<n)
    (l : 0<s) (d : s<q) (h : q<u)
    (W : p*u=(m:Rat)) (R : 2*p*m*r=(m:Rat)^2+6*p*n)
    (a : p*s*(2*(r-q)+s)=6*(i:Rat))
    (b : p*(q^2-s^2)=6*(j:Rat)) : False := by
  have g := Rat.natCast_pos.mpr (show 0<m by omega)
  have v := Rat.natCast_pos.mpr (show 0<p by omega)
  have f := Rat.mul_pos v g
  apply scaled (U:=p*m*s) (V:=p*m*q) hp lp w N I J (by omega)
    (Rat.mul_pos f l) (Rat.mul_lt_mul_of_pos_left d f)
  · have e := Rat.mul_lt_mul_of_pos_left h f
    rw [show (p:Rat)*m*u=(m:Rat)^2 by rw [show (p:Rat)*m*u=p*u*m by grind,W];grind] at e
    exact e
  · have e := congrArg (fun z : Rat => p*(m:Rat)^2*z) a
    dsimp only at e
    rw [show 6*p*n+(m:Rat)^2=2*p*m*r by grind];grind
  · have e := congrArg (fun z : Rat => p*(m:Rat)^2*z) b
    dsimp only at e;grind

end Narrow
