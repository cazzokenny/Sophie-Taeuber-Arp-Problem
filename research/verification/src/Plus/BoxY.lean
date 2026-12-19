import Plus.BoxDen
open Poly Junction
namespace Trap
set_option maxHeartbeats 1800000
variable {p m i j : Nat} {w s t : Rat}

theorem sectors (a : p*(w-s)*t=3*(i:Rat)) (b : p*s*(s+2*t)=6*(j:Rat)) :
    p*s^2*(w-s)=6*(j*w-((i:Rat)+j)*s) := by
  have P := congrArg (fun x : Rat => x*(w-s)) b
  have Q := congrArg (fun x : Rat => x*s) a
  dsimp only at P Q
  grind

/-- Either possible width after moving the opposite pair of rays to the lower left. -/
theorem boxY (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (W : w=1 ∨ p*w=3*(m:Rat)) (l : 0<s) (r : s<w)
    (a : p*(w-s)*t=3*(i:Rat)) (b : p*s*(s+2*t)=6*(j:Rat)) : False := by
  have e := sectors a b
  rcases W with z|z
  · subst w
    obtain ⟨a,la,ra,_⟩ := denominator (k:=p) (m:=1) (i:=-6*(i+j:Int)) (j:=6*j)
      l (by simpa) (primeFree hp) (by
        simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_natCast,
          Rat.intCast_ofNat,Rat.natCast_ofNat];grind)
    omega
  let x := (p:Rat)*s/3
  have h : x*3=p*s := Rat.div_mul_cancel (by decide)
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have L := Rat.mul_pos P l
  have R := Rat.mul_lt_mul_of_pos_left r P
  apply cubic (m:=m) (x:=x) (i:=i) (j:=j) hp lp (by omega) (by grind) (by grind)
  have B := congrArg (fun y : Rat => p*y) e
  dsimp only at B
  have F : p*(w-s)=3*((m:Rat)-x) := by grind
  have D := congrArg (fun y : Rat => p*y) B
  dsimp only at D
  have f1 : (p:Rat)*(p*(p*s^2*(w-s)))=(p*s)^2*(p*(w-s)) := by grind
  have f2 : (p:Rat)*(p*(6*(j*w-((i:Rat)+j)*s)))=6*p*(j*(p*w)-((i:Rat)+j)*(p*s)) := by grind
  rw [f1,f2,F,z,←h] at D;grind
#print axioms boxY
end Trap
