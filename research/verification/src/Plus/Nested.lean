import Plus.NestedHigh
open Poly Peel
namespace Junction
set_option maxHeartbeats 1200000
variable {p i j m : Nat} {x v : Rat}

theorem rightCase (hp : IsPrime p) (big : 11≤p) (xx : 1≤x)
    (lo : 0≤v) (hi : v<1)
    (f : 6*j=p*(2*x*(x+v)-(x-1)^2-(x+v-1)^2))
    (g : 3*i=(2*p-3*m-p*(x+v))*(1-v)) :
    v=0 ∧ 1<x ∧ (p:Rat)*(2-x)=3*(i+m) := by
  have z : v=0 := by
    apply offset (primeFree hp) lo hi (8*p-12*m-6*j) (12*i-6*p+12*m+6*j)
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat]
    have t := congrArg (fun w : Rat => w*(1-v)) f;dsimp only at t;grind
  subst v
  have e : (p:Rat)*(2-x)=3*(i+m) := by grind
  refine ⟨rfl,?_,e⟩
  by_cases h : x=1
  · have k : p=3*(i+m) := Rat.natCast_inj.mp (by
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat];grind)
    have := hp.2 3 (by omega) (by omega);omega
  grind

/-- In units of the original side, x=1+u, y=x+v.
The two hypotheses are twice the clipped areas multiplied by p. -/
theorem nested (hp : IsPrime p) (big : 11≤p) (ma : 0<m) (mb : 3*m<p)
    (hx : 0<x) (lo : 0≤v) (hi : v<1) (b : p*(x+v)<2*p-3*m)
    (f : 6*j=p*(2*x*(x+v)-(max (x-1) 0)^2-(max (x+v-1) 0)^2))
    (g : 6*i=2*(2*p-3*m-p*(x+v))*(1-v)-p*(max (1-(x+v)) 0)^2) :
    v=0 ∧ 1<x ∧ (p:Rat)*(2-x)=3*(i+m) ∧ 0<i ∧ 3*(i+m)<p := by
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  by_cases xx : 1≤x
  · have f1 := rightCase (i:=i) (m:=m) (j:=j) hp big xx lo hi (by grind) (by grind)
    obtain ⟨rfl,w,e⟩ := f1
    have h := Rat.mul_lt_mul_of_pos_left w P
    have l : 3*(i+m)<p := Rat.natCast_lt_natCast.mp (by
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat];grind)
    have z : 0<i := by
      by_cases u : i=0
      · rw [u] at e;simp at e;grind
      omega
    exact ⟨rfl,w,e,z,l⟩
  have sm : x<1 := by grind
  let y := p*(x+v)
  have hy : 0<y := Rat.mul_pos P (by grind)
  have ey : y=p*(x+v) := rfl
  have a := congrArg (fun t : Rat => t*p) f
  have c := congrArg (fun t : Rat => t*p) g
  dsimp only at a c
  exfalso
  by_cases u : x+v<1
  · have h := Rat.mul_lt_mul_of_pos_left u P
    rw [show max (1-(x+v)) 0=1-(x+v) by grind] at c
    rw [show max (x-1) 0=0 by grind,show max (x+v-1) 0=0 by grind] at f
    exact low (i:=i) (j:=j) hp big ma mb hx sm hy (by grind) (by grind) (by grind)
  by_cases w : x+v=1
  · exact middle (i:=i) (j:=j) hp ma mb hx sm (by grind) (by grind)
  have h := Rat.mul_lt_mul_of_pos_left (show 1<x+v by grind) P
  rw [show max (1-(x+v)) 0=0 by grind] at c
  rw [show max (x-1) 0=0 by grind,show max (x+v-1) 0=x+v-1 by grind] at a
  exact high (x:=x) (y:=y) (i:=i) (j:=j) hp ma mb (by grind) b (by grind) (by grind)
#print axioms nested
end Junction
