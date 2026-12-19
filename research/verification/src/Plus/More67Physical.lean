import Plus.More67Raw
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {k S a b m i j R x y D s t G U B C W : Nat} {d : Row}

theorem rawArea (p : 0<G) (e : R=G*U) (f : y=prime*(G*B))
    (q : x*y=48*m*prime*R^2) : x*B=G*(48*m*U^2) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<prime) p)
  rw [show prime*G*(x*B)=x*y by rw [f];ac_rfl,q,e,Nat.mul_pow,Nat.pow_two G]
  ac_rfl

theorem rawEquation (l : 0<G) (e : R=G*U) (f : D=prime*(G*C))
    (q : s*B=G*W) (z : s^2*D+96*i*prime*R^2*s=96*j*prime*R^2*D) :
    W*C*(W*C+96*i*U^2*B)=96*j*prime*U^2*C^2*B^2 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<prime) (Nat.pow_pos l (n:=3)))
  calc
    _ = prime*G*((G*W)^2*C^2+96*i*U^2*G*(G*W)*B*C) := by grind
    _ = (s^2*D+96*i*prime*R^2*s)*(B^2*C) := by rw [←q,e,f];grind
    _ = _ := by rw [z,e,f];grind

theorem Junction.reduce (z : Junction k R x D s t i j) (p : Width k m R x a b)
    (cap : k≤1692338) (sideEq : k*S=R) (yp : 0<y) (yl : y≤prime*R)
    (area : x*y=48*m*prime*R^2) :
    ∃U B C W, Common k S U ∧ Y k U B C i j m W := by
  obtain ⟨u,hy,dy⟩ := p.measure area
  obtain ⟨v,hd,dd⟩ := z.distance p cap
  obtain ⟨G,U,B,C,gp,up,e,h,f,cop⟩ := normalize p.rp u v
  have yu : y=prime*(G*B) := hy.trans (congrArg (prime*·) h)
  have dc : D=prime*(G*C) := hd.trans (congrArg (prime*·) f)
  have common := consume gp e sideEq h f cop
    (show R∣a*b*u by rw [show a*b*u=b*(a*u) by ac_rfl];exact Nat.dvd_mul_left_of_dvd dy _)
    (show R∣a*b*v by rw [Nat.mul_assoc];exact Nat.dvd_mul_left_of_dvd dd _) p.factors
  have bp := Nat.pos_of_dvd_of_pos (show B∣y from ⟨prime*G,by rw [yu];ac_rfl⟩) yp
  have cp := Nat.pos_of_dvd_of_pos (show C∣D from ⟨prime*G,by rw [dc];ac_rfl⟩) z.dp
  have xb := rawArea gp e yu area
  have l : G∣s*B := by
    apply (Nat.dvd_add_iff_left (show G∣D*B from ⟨prime*C*B,by rw [dc];ac_rfl⟩)).mpr
    rw [←Nat.add_mul,z.sum,xb];exact Nat.dvd_mul_right _ _
  obtain ⟨W,q⟩ := l
  have wp := Nat.pos_of_dvd_of_pos (show W∣s*B from ⟨G,by rw [q,Nat.mul_comm]⟩) (Nat.mul_pos z.sp bp)
  have r : G*(W+prime*C*B)=x*B := by
    rw [Nat.mul_add,←q,show G*(prime*C*B)=D*B by rw [dc];ac_rfl,←Nat.add_mul,z.sum]
  refine ⟨U,B,C,W,common.1,up,bp,cp,wp,?_,subcop p.unit common.2 (Nat.dvd_refl _),
    cop,by have := z.weights;omega,Nat.eq_of_mul_eq_mul_left gp (r.trans xb),?_,
    rawEquation gp e dc q z.identity⟩
  · rw [yu,e] at yl
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left yl (by decide : 0<prime)) gp
  apply Nat.le_of_mul_le_mul_left _ gp
  rw [r,show G*(48*k*U*B)=48*k*R*B by rw [e];ac_rfl]
  exact Nat.mul_le_mul_right _ p.limit

/-- No assumed normalized denominator or coprimality in this statement. -/
theorem fromJunction (r : d∈rows) (sp : 0<S)
    (e : d.k.toNat*S=R) (route : Route d.k.toNat m a b)
    (width : b*x=48*a*R) (yp : 0<y) (yl : y≤prime*R)
    (area : x*y=48*m*prime*R^2) (z : Junction d.k.toNat R x D s t i j) :
    185655063≤S ∧ Restriction d.k.toNat S ∧ (∀q n,IsPrime q → ¬S∣q^n) := by
  have cap := rowLimits r
  have rp : 0<R := by rw [←e];exact Nat.mul_pos cap.1 sp
  obtain ⟨_,_,w⟩ := route.width rp width cap.2
  obtain ⟨_,_,_,_,common,p⟩ := z.reduce w cap.2 e yp yl area
  obtain ⟨l,g⟩ := firstY r sp common.divides p
  exact ⟨l,g,fun _ _ q => noPrimePower g.2.2.2 q⟩
end More67.Scale
