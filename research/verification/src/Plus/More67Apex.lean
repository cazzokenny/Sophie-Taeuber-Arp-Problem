import Plus.More67Prefix
namespace More67
open Narrow Count15
set_option maxHeartbeats 1800000
variable {a b k j u v D E : Nat}

structure Apex (a b k j u v D E : Nat) : Prop where
  index : 1≤j ∧ j≤2
  up : 0<u
  vp : 0<v
  limit : u≤k*v
  cop : u.Coprime v
  first : D+24*u^2=j*prime*v^2
  step : E=D+prime*v^2
  depth : v^2≤D
  cross : a*(v*D)=b*(u*E)

theorem lowerD (h : u≤k*v) (s : k≤1700000) (l : 1≤j) :
    v^2+24*u^2 ≤ j*prime*v^2 := by
  calc
    _ ≤ v^2+24*(k*v)^2 := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) _
    _ = (1+24*k^2)*v^2 := by rw [Nat.mul_pow];grind
    _ ≤ j*prime*v^2 := by
      apply Nat.mul_le_mul_right
      have c := Nat.pow_le_pow_left s 2
      have d := Nat.mul_le_mul_right prime l
      unfold prime at d ⊢;omega

theorem toApex (pa : 0<a) (pb : 0<b) (wk : a≤k*b) (cap : k≤1700000)
    (l : 1≤j) (h : j≤2)
    (r : Root (Yeq (24*(a:Int)^2) (prime*(b:Int)^2) 1 j)) :
    ∃u v D E,Apex a b k j u v D E := by
  obtain ⟨x,y,p,m,e⟩ := r
  have ax : 0<(a:Int)*x := Int.mul_pos (by omega) p
  have ay : 0<(b:Int)*y := Int.mul_pos (by omega) (by omega)
  obtain ⟨s,t,g,f,z,gp,c⟩ := Gate66.primitive ax ay
  have sp : 0<s := Int.lt_of_mul_lt_mul_left (show g*0<g*s by rw [Int.mul_zero,←f];omega) (by omega)
  have tp : 0<t := Int.lt_of_mul_lt_mul_left (show g*0<g*t by rw [Int.mul_zero,←z];omega) (by omega)
  have hi : s≤(k:Int)*t := by
    apply Int.le_of_mul_le_mul_left _ gp
    rw [←f,show g*((k:Int)*t)=k*((b:Int)*y) by rw [z];ac_rfl,←Int.mul_assoc]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt m) (by omega))
      (Int.mul_le_mul_of_nonneg_right (by rw [←Int.natCast_mul];omega) (by omega))
  let u := s.natAbs
  let v := t.natAbs
  have se : (u:Int)=s := Int.natAbs_of_nonneg (Int.le_of_lt sp)
  have te : (v:Int)=t := Int.natAbs_of_nonneg (Int.le_of_lt tp)
  have uk : u≤k*v := by
    have r : (u:Int)≤↑(k*v) := by rw [Int.natCast_mul,se,te];exact hi
    omega
  have low := lowerD uk cap l
  let D := j*prime*v^2-24*u^2
  let E := D+prime*v^2
  have eqD : D+24*u^2=j*prime*v^2 := by unfold D;omega
  refine ⟨u,v,D,E,⟨l,h⟩,by omega,by omega,uk,c.symm,eqD,rfl,by unfold D;omega,?_⟩
  have norm : 24*s^2*(y-x)=prime*t^2*(j*y-(1+j)*x) := by
    apply Int.eq_of_mul_eq_mul_left (show g^2≠0 from Int.ne_of_gt (Int.pow_pos gp))
    unfold Yeq at e
    calc
      _ = 24*((a:Int)*x)^2*(y-x) := by rw [f];grind
      _ = prime*((b:Int)*y)^2*(j*y-(1+j)*x) := by grind
      _ = _ := by rw [z];grind
  have de : (D:Int)+24*s^2=j*prime*t^2 := by
    rw [←se,←te]
    have w := congrArg (fun n : Nat => (n:Int)) eqD
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at w
    exact w
  have ee : (E:Int)=D+prime*t^2 := by
    unfold E;rw [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,te]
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
