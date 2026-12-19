import Plus.MintyVI
open Std Lean.Grind Orientation.Four
namespace Frames39.Minty
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Preimages of open affine rays are neighbourhoods at zero. -/
def near (f : K → K) :=
  ∀ a b,0<a*f 0+b → around (fun t => 0<a*f t+b) 0
variable {f g : K → K}

theorem affineNear (x y : K) : near (fun t => x+t*y) := by
  intro a b h
  obtain ⟨l,r,p,q,z⟩ := linearAround (m:=a*y) (k:=a*x+b) (t:=0) (by grind)
  exact ⟨l,r,p,q,by intro t u v;have := z _ u v;grind⟩
theorem constNear (x : K) : near (fun _ => x) := by
  intro a b h;exact ⟨-1,1,by grind,by grind,fun _ _ _ => h⟩
theorem near.plus (p : near f) (q : near g) : near (fun t => f t+g t) := by
  intro a b h
  obtain ⟨c,u,v⟩ := between (show -(a*g 0)<a*f 0+b by grind)
  obtain ⟨l,r,j,k,w⟩ := interAround (p a (b-c) (by grind)) (q a c (by grind))
  exact ⟨l,r,j,k,by intro t u v;have := w _ u v;grind⟩
theorem near.minus (p : near f) (q : near g) : near (fun t => f t-g t) := by
  have r : near (fun t => -g t) := by
    intro a b h
    obtain ⟨l,r,u,v,k⟩ := q (-a) b (by grind)
    exact ⟨l,r,u,v,by intro t j d;have := k _ j d;grind⟩
  rw [show (fun t => f t-g t)=(fun t => f t+ -g t) by funext;grind]
  exact p.plus r

theorem near.mul (p : near f) (q : near g) : near (fun t => f t*g t) := by
  intro a b h
  obtain ⟨l,r,u,v,k⟩ := linearAround (m:=a*g 0) (k:=b) (t:=f 0) (by grind)
  obtain ⟨s,w,i⟩ := between u;obtain ⟨z,j,d⟩ := between v
  have a1 := k s w (by grind);have b1 := k z (by grind) d
  obtain ⟨x,y,lo,hi,e⟩ := interAround
    (interAround (p 1 (-s) (by grind)) (p (-1) z (by grind)))
    (interAround (q (a*s) b (by grind)) (q (a*z) b (by grind)))
  refine ⟨x,y,lo,hi,?_⟩
  intro t l1 r1
  obtain ⟨⟨i1,i2⟩,j1,j2⟩ := e t l1 r1
  by_cases u : 0≤a*g t
  · have := OrderedRing.mul_le_mul_of_nonneg_left (show s≤f t by grind) u;grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (show f t≤z by grind)
    (show 0≤ -(a*g t) by grind)
  grind
theorem invertPositive {a b t : K} (n : t≠0) :
    0<a*t⁻¹+b ↔ 0<(a+b*t)*t := by
  have d : (a*t⁻¹+b)*t^2=(a+b*t)*t := by
    rw [show (a*t⁻¹+b)*t^2=a*(t⁻¹*t)*t+b*t^2 by grind,Field.inv_mul_cancel n];grind
  have o := OrderedRing.sq_pos n
  constructor
  · intro h;have := OrderedRing.mul_lt_mul_of_pos_right h o;grind
  intro h
  by_cases z : 0<a*t⁻¹+b
  · exact z
  have := OrderedRing.mul_le_mul_of_nonneg_right (show a*t⁻¹+b≤0 by grind)
    (show 0≤t^2 by grind);grind
theorem near.inv (p : near f) (n : f 0≠0) : near (fun t => (f t)⁻¹) := by
  intro a b h
  have o := (invertPositive n).mp h
  have m := ((constNear a).plus ((constNear b).mul p)).mul p
  obtain ⟨x,y,i,j,k⟩ := m 1 0 (by grind)
  refine ⟨x,y,i,j,?_⟩
  intro t u v
  have z := k t u v;dsimp only at z
  have r : f t≠0 := by intro e;rw [e] at z;grind
  exact (invertPositive r).mpr (by grind)
#print axioms near.inv
end Frames39.Minty
