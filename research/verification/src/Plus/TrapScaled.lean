import Plus.TrapFinal
open Poly Contact Fork
namespace Trap
set_option maxHeartbeats 1700000
variable {p m n i j : Nat}

theorem integralPair {X Y : Rat} {c a b : Int} (x : 0<X) (y : 0<Y)
    (e : X*Y=b) (f : (X-Y)*(2*c-X-3*Y)=a) :
    ∃ L K : Int, X=L ∧ 3*Y=K := by
  have t (q) (hp : IsPrime q) := localPair hp (O.integer q c)
    ((O.integer q b).change e.symm) ((O.integer q a).change f.symm)
  obtain ⟨L,l⟩ := Thin.whole x (fun q h => (t q h).1)
  obtain ⟨K,k⟩ := Thin.whole (show 0<3*Y by grind) (fun q h => (t q h).2)
  exact ⟨L,K,by rw [Rat.intCast_natCast,l],by rw [Rat.intCast_natCast,k]⟩

theorem scaled {U V : Rat} (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p)
    (N : n≤m) (I : 0<i) (J : 0<j) (S : j<m)
    (l : 0<U) (r : U<V) (u : V<3*(m:Rat)^2)
    (a : U*(2*p*n+3*(m:Rat)^2-2*V+U)=6*i*p*(m:Rat)^2)
    (b : V^2-U^2=6*j*p*(m:Rat)^2) : False := by
  obtain ⟨X,Y,h,k⟩ := integralPair (X:=V+U) (Y:=V-U) (c:=2*p*n+3*(m:Int)^2)
      (a:=24*i*p*(m:Int)^2) (b:=6*j*p*(m:Int)^2) (by grind) (by grind)
      (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow];grind)
      (by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
        Rat.intCast_add];grind)
  have e : X*Y=18*(j:Int)*p*m^2 := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,←h,←k];grind
  have f : (3*X-Y)*(4*p*n+6*(m:Int)^2-X-Y)=72*i*p*m^2 := by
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
  obtain ⟨c,d⟩ := residues hp lp (by omega) (by omega) (by omega) (by omega) l1 l3 l2 l4 e f
  rw [d] at l5 l6 f
  exact last hp lp (by omega) (by omega) (by omega) (by omega) l5 l6 c f
#print axioms scaled
end Trap
