import Plus.StepDense
open Poly Peel Gaps05
namespace Density05
set_option maxHeartbeats 1500000
variable {p i j : Nat} {x y z : Rat}

structure Profile (p i j : Nat) (x y z : Rat) : Prop where
  ready : Parameters p i j
  one : 0<x
  two : x<y
  three : y<z
  first : y^2-x^2=6*(i:Rat)*p
  second : z^2-y^2=6*(j:Rat)*p

theorem window (h : Parameters p i j) (g : Gaps p i j) {a b : Rat}
    (n : 0≤a) (k : a<b) :
    ∃ x y z, Profile p i j x y z ∧ a<x ∧ x<b := by
  obtain ⟨x,y,z,l,r,m,t,u,v⟩ := density h g n k
  rw [Rat.intCast_natCast] at u v
  have q := Rat.natCast_pos.mpr (show 0<p by have := h.large;omega)
  have w := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<i by have := h.il;omega)) q
  have s := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<j by have := h.jl;omega)) q
  exact ⟨x,y,z,⟨h,by grind,Guill05.less (by grind) m (by grind),Guill05.less m t (by grind),u,v⟩,l,r⟩

theorem Profile.total (f : Profile p i j x y z) :
    (z-x)^2+2*x*(z-x)=6*((i:Rat)+j)*p := by
  have := f.first;have := f.second;grind

theorem Profile.different (f : Profile p i j x y z) (sm : (z-x)^2<6*p) :
    z-y≠y-x := by
  intro e
  have a := f.first;have b := f.second
  have h := f.two
  have q := Rat.mul_pos (show 0<y-x by grind) (show 0<y-x by grind)
  rw [show z=y+(y-x) by grind] at b sm
  have t := Rat.natCast_pos.mpr (show 0<p by have := f.ready.large;omega)
  by_cases w : j≤i
  · have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr w) (Rat.le_of_lt t)
    grind
  have r := Rat.natCast_le_natCast.mpr (show i+1≤j by omega)
  rw [Peel.cast1] at r
  have := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt t);grind

theorem short (h : Parameters p i j) (g : Gaps p i j) :
    ∃ x y z, Profile p i j x y z ∧ (z-x)^2<6*p := by
  have t := Rat.natCast_pos.mpr (show 0<p by have := h.large;omega)
  have l := Rat.natCast_pos.mpr (show 0<i by have := h.il;omega)
  have r := Rat.natCast_pos.mpr (show 0<j by have := h.jl;omega)
  let M := 6*((i:Rat)+j)*p
  have e : 0<M := Rat.mul_pos (by grind) t
  obtain ⟨x,y,z,f,u,_⟩ := window h g (Rat.le_of_lt e) (show M<M+1 by grind)
  have s : 0<z-x := by have := f.two;have := f.three;grind
  have v : (z-x)^2+2*x*(z-x)=M := f.total
  have b : z-x<1 := by
    by_cases k : z-x<1
    · exact k
    have := Rat.mul_nonneg (show 0≤z-x-1 by grind) (Rat.le_of_lt f.one)
    have := Rat.mul_pos s s;grind
  have := Rat.mul_pos (show 0<1-(z-x) by grind) (show 0<1+(z-x) by grind)
  have q : (1:Rat)≤p := by simpa using Rat.natCast_le_natCast.mpr (show 1≤p by have := h.large;omega)
  exact ⟨x,y,z,f,by grind⟩

theorem near (h : Parameters p i j) (lp : 19≤p) (g : Gaps p i j) :
    ∃ x y z, Profile p i j x y z ∧ (z-x)^2<6*p ∧ 21<2*(z-x) := by
  have t : (19:Rat)≤p := by simpa using Rat.natCast_le_natCast.mpr lp
  have l : (1:Rat)≤i := by simpa using Rat.natCast_le_natCast.mpr (show 1≤i by have := h.il;omega)
  have r := Rat.natCast_pos.mpr (show 0<j by have := h.jl;omega)
  let M := 6*((i:Rat)+j-1)*p
  have e : 0<M := Rat.mul_pos (by grind) (by grind)
  have k : 0<M/21 := by rw [Rat.div_def];exact Rat.mul_pos e (Rat.inv_pos.mpr (by decide))
  obtain ⟨x,y,z,f,u,v⟩ := window h g (Rat.le_of_lt k) (show M/21<M/21+1/10 by grind)
  have c := Rat.div_mul_cancel (a:=M) (by decide : (21:Rat)≠0)
  have o := Rat.div_mul_cancel (a:=1) (by decide : (10:Rat)≠0)
  have s : 0<z-x := by have := f.two;have := f.three;grind
  have total : (z-x)^2+2*x*(z-x)=M+6*p := by unfold M;have := f.total;grind
  have rh : 21<2*(z-x) := by
    by_cases b : 21<2*(z-x)
    · exact b
    have := Rat.mul_nonneg (show 0≤21-2*(z-x) by grind) (show 0≤21+2*(z-x) by grind)
    have := Rat.mul_nonneg (show 0≤21-2*(z-x) by grind) (Rat.le_of_lt f.one)
    grind
  have := Rat.mul_lt_mul_of_pos_right rh f.one
  exact ⟨x,y,z,f,by grind,rh⟩
end Density05
