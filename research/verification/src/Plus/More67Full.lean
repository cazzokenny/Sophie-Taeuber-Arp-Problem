import Plus.More67Common
namespace More67
open Narrow Count15
set_option maxHeartbeats 1800000
variable {a b k i j u v D E : Nat}

structure Full (a b k i j u v D E : Nat) : Prop where
  index : 1≤i ∧ 1≤j ∧ i+j≤k
  up : 0<u
  vp : 0<v
  limit : u<k*v
  cop : u.Coprime v
  first : D+24*u^2=j*prime*v^2
  step : E=D+i*prime*v^2
  cross : a*(v*D)=b*(u*E)

theorem toFull (pa : 0<a) (pb : 0<b) (wk : a≤k*b) (cap : k≤1700000)
    (ip : 1≤i) (l : 1≤j) (h : i+j≤k)
    (r : Root (Yeq (24*(a:Int)^2) (prime*(b:Int)^2) i j)) :
    ∃u v D E,Full a b k i j u v D E := by
  obtain ⟨x,y,p,m,e⟩ := r
  have ax : 0<(a:Int)*x := Int.mul_pos (by omega) p
  have ay : 0<(b:Int)*y := Int.mul_pos (by omega) (by omega)
  obtain ⟨s,t,g,f,z,gp,c⟩ := Gate66.primitive ax ay
  have sp : 0<s := Int.lt_of_mul_lt_mul_left (show g*0<g*s by rw [Int.mul_zero,←f];omega) (by omega)
  have tp : 0<t := Int.lt_of_mul_lt_mul_left (show g*0<g*t by rw [Int.mul_zero,←z];omega) (by omega)
  have hi : s<(k:Int)*t := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt gp)
    rw [←f,show g*((k:Int)*t)=k*((b:Int)*y) by rw [z];ac_rfl,←Int.mul_assoc]
    exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_left m (by omega))
      (Int.mul_le_mul_of_nonneg_right (by rw [←Int.natCast_mul];omega) (by omega))
  let u := s.natAbs
  let v := t.natAbs
  have se : (u:Int)=s := Int.natAbs_of_nonneg (Int.le_of_lt sp)
  have te : (v:Int)=t := Int.natAbs_of_nonneg (Int.le_of_lt tp)
  have uk : u<k*v := by
    have r : (u:Int)<↑(k*v) := by rw [Int.natCast_mul,se,te];exact hi
    omega
  have low := lowerD (Nat.le_of_lt uk) cap l
  let D := j*prime*v^2-24*u^2
  let E := D+i*prime*v^2
  have eqD : D+24*u^2=j*prime*v^2 := by unfold D;omega
  refine ⟨u,v,D,E,⟨ip,l,h⟩,by omega,by omega,uk,c.symm,eqD,rfl,?_⟩
  have norm : 24*s^2*(y-x)=prime*t^2*(j*y-(i+j)*x) := by
    apply Int.eq_of_mul_eq_mul_left (show g^2≠0 from Int.ne_of_gt (Int.pow_pos gp))
    unfold Yeq at e
    calc
      _ = 24*((a:Int)*x)^2*(y-x) := by rw [f];grind
      _ = prime*((b:Int)*y)^2*(j*y-(i+j)*x) := by grind
      _ = _ := by rw [z];grind
  have de : (D:Int)+24*s^2=j*prime*t^2 := by
    rw [←se,←te]
    have w := congrArg (fun n : Nat => (n:Int)) eqD
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at w
    exact w
  have ee : (E:Int)=D+i*prime*t^2 := by
    unfold E;simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,te]
  have ratio : y*D=x*E := by
    have e₁ := congrArg (y*·) de
    have e₂ := congrArg (x*·) de
    rw [ee];grind
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_mul,se,te]
  apply Int.eq_of_mul_eq_mul_left (show g≠0 by omega)
  calc
    _ = a*b*(y*D) := by rw [show g*((a:Int)*(t*D))=(a:Int)*(g*t)*D by ac_rfl,←z];ac_rfl
    _ = _ := by rw [ratio,show g*((b:Int)*(s*E))=(b:Int)*(g*s)*E by ac_rfl,←f];ac_rfl
end More67
