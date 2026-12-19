import Plus.Work69RejectY101
import Plus.DoubleCount
open Ring65 Fork
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem branchY101 {h u v : Rat} (g : Domain h u v)
    (f : Compatible 9 h u v) (l0 : 0≤u-h) (l1 : u-1≤0) (l2 : 0≤v-h) : False := by
  obtain ⟨i,j,k,pi,pj,pk,pn,x,y,z⟩ := f
  obtain ⟨ga,gb,gc,gd,ge⟩ := g
  let w : Five := ⟨i,j,k,9-(i+j+k),1⟩
  have ok : w.legal 10 := by simp only [Five.legal,w];omega
  simp only [tip,roof,Rat.natCast_ofNat] at x y z
  rw [show max (u-h) 0=(u-h) by grind,show max (u-1) 0=0 by grind] at x
  rw [show max (v-h) 0=(v-h) by grind,show max (v-1) 0=0 by grind] at y
  rw [show max (u-h) 0=(u-h) by grind,show max (v-h) 0=(v-h) by grind] at z
  have e0 : 3*(-h^2+u^2+2*u)=2*w.center := by dsimp only [w];grind
  have e1 : 3*(-h^2+v^2+2*v)=2*w.bottom := by dsimp only [w];grind
  have e2 : 3*(3*h^2-2*h*u-2*h*v+2*h)=2*w.right := by dsimp only [w];grind
  have pass := certifyY101 (h:=h) (u:=u) (v:=v) (w:=w)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    e0 e1 e2 rfl
  exact rejectY101 (h:=h) (u:=u) (v:=v) e0 e1 e2 ok pass

end Branch69
