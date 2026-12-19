import Plus.Work69RejectZ001
import Plus.TridentFrame
open Ring65 Trident
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem branchZ001 {a b c d : Rat} (g : Path a b c d)
    (f : Fits 9 a b c d) (o : 0≤b+c)
    (l0 : a≤0) (l1 : a+b≤0) (l2 : 0≤d) : False := by
  obtain ⟨⟨i,pi,_,x⟩,⟨j,pj,_,y⟩,⟨k,pk,_,z⟩,⟨m,pm,_,r⟩⟩ := f
  obtain ⟨ga,gb,gc,gd,ge⟩ := g
  unfold inside at ga gb gc
  let w : Five := ⟨i,j,k,m,9-(i+j+k+m)⟩
  simp only [tip,mid,Rat.natCast_ofNat] at x y z r
  rw [show max (a) 0=0 by grind,show max (a+b) 0=0 by grind] at x
  rw [show max (-a) 0=(-a) by grind,show max (-(b+c)) 0=0 by grind] at y
  rw [show max (- -d) 0=(- -d) by grind,show max (-(-c + -b)) 0=b+c by grind] at z
  rw [show max (-d) 0=0 by grind,show max (-d + -c) 0=0 by grind] at r
  have e0 : 3*(2*a^2+2*a*b+4*a+2*b+2)=2*w.center := by dsimp only [w];grind
  have e1 : 3*(-a^2-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom := by dsimp only [w];grind
  have e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right := by dsimp only [w];grind
  have e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top := by dsimp only [w];grind
  obtain ⟨pass,small⟩ := certifyZ001 (a:=a) (b:=b) (c:=c) (d:=d) (w:=w)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    e0 e1 e2 e3
  have ok : w.legal 9 := by simp only [Five.legal,w] at small ⊢;omega
  exact rejectZ001 (a:=a) (b:=b) (c:=c) (d:=d) (by grind) e0 e1 e2 e3 ok pass

end Branch69
