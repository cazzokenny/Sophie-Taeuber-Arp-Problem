import Plus.LinkResidues
open Poly Peel Trap
namespace Link
set_option maxHeartbeats 2400000
variable {p m n i j : Nat}
theorem scaledOdd {U V : Rat} (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p)
    (N : 2*n<m) (odd : ¬2∣m) (J : 0<j) (S : j<n)
    (l : 0<U) (r : U<V) (u : V<3*(m:Rat)^2)
    (a : U*(8*p*n+3*(m:Rat)^2-2*V+U)=24*i*p*(m:Rat)^2)
    (b : V^2-U^2=24*j*p*(m:Rat)^2) : False := by
  obtain ⟨X,Y,h,k⟩ := integralPair (X:=V+U) (Y:=V-U) (c:=8*p*n+3*(m:Int)^2)
      (a:=96*i*p*(m:Int)^2) (b:=24*j*p*(m:Int)^2) (by grind) (by grind)
      (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow];grind)
      (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
        Rat.intCast_add];grind)
  have e : X*Y=72*(j:Int)*p*m^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,←h,←k];grind
  have f : (3*X-Y)*(16*p*n+6*(m:Int)^2-X-Y)=288*i*p*m^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
      Rat.intCast_add,Rat.intCast_sub,←h,←k];grind
  have L : 0<X ∧ 0<Y ∧ X<6*(m:Int)^2 ∧ Y<9*(m:Int)^2 ∧ Y<3*X ∧ 3*X+Y<18*(m:Int)^2 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply Rat.intCast_lt_intCast.mp
      simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
        Rat.intCast_add,←h,←k];grind
  obtain ⟨l1,l2,l3,l4,l5,l6⟩ := L
  have E : X*Y=18*(4*(j:Int))*p*m^2 := by grind
  have F : (3*X-Y)*(4*p*(4*n)+6*(m:Int)^2-X-Y)=72*(4*i)*p*m^2 := by grind
  obtain ⟨_,d⟩ := wider hp lp (by omega) (by omega) (by omega) (by omega) l1 l3 l2 l4 E F
  rw [d] at E F
  exact lastOdd hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) E F
#print axioms scaledOdd
end Link
