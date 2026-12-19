import Plus.CubicBoard
open Poly Peel Junction
namespace Three.Grid
set_option maxHeartbeats 2400000
variable {p : Nat} {s H : Int} {d : Rat}

theorem swapArm (g : Arm (p/3) p ((s:Rat)*d) ((H:Rat)*d)) :
    Arm (p/3) p ((H:Rat)*d) ((s:Rat)*d) := by
  obtain ⟨w,u,v⟩ := g
  refine ⟨w,u,?_⟩;unfold Either at v ⊢;grind

theorem noY (hp : IsPrime p) (lo : 11≤p) (ps : 0<s) (ph : 0<H) (pd : 0<d)
    (g : Arm (p/3) p ((s:Rat)*d) ((H:Rat)*d)) : NoY s H := by
  intro u v l b f z
  have U := Rat.mul_pos (castPos l) pd
  have E := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr b) (show 0≤d by grind)
  rw [Rat.intCast_add] at E
  have a := congrArg (fun t : Int => (t:Rat)) f
  have c := congrArg (fun t : Int => (t:Rat)) z
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at a c
  apply alternating (A:=((s:Rat)*d-u*d)*(v*d)) (u:=u*d) (v:=v*d) hp lo g
  refine ⟨Rat.mul_pos (castPos ps) pd,Rat.mul_pos (castPos ph) pd,U,by grind,rfl,?_,?_⟩
  · have w := Rat.div_mul_cancel (a:=((u:Rat)*d)^2) (show (2:Rat)≠0 by decide)
    have j := congrArg (fun t : Rat => t*d^2) a
    have k := congrArg (fun t : Rat => t*d^2) c
    dsimp only at j k;grind
  have j := congrArg (fun t : Rat => t*d^2) a
  dsimp only at j;grind

theorem narrow (h : Counts (p/3) p) (ps : 0<s) (ph : 0<H) (pd : 0<d)
    (g : Arm (p/3) p ((s:Rat)*d) ((H:Rat)*d)) : 2*s*H<3*s^2 := by
  have x := Rat.mul_pos (castPos ps) pd
  have y := Rat.mul_pos (castPos ph) pd
  obtain ⟨R,b,t⟩ := ratios h g x y
  have j := fits h
  have ⟨l,u⟩ : Fits R := by rcases b with rfl|rfl;exact j.1;exact j.2
  have e : 2*((H:Rat)*d)<3*((s:Rat)*d) := by
    rcases t with t|t
    · have g := Rat.mul_nonneg (show 0≤13*R-9 by grind) (show 0≤(H:Rat)*d by grind)
      rw [show (13*R-9)*((H:Rat)*d)=13*(R*(H*d))-9*(H*d) by grind,t] at g;grind
    have g := Rat.mul_pos (show 0<1-R by grind) x
    rw [show (1-R)*((s:Rat)*d)=s*d-R*(s*d) by grind,t] at g;grind
  have z : 2*H<3*s := Rat.intCast_lt_intCast.mp (by
    simp only [Rat.intCast_mul,Rat.intCast_ofNat];apply Peel.small pd;grind)
  have := Int.mul_lt_mul_of_pos_left z ps;grind

theorem suitable (hp : IsPrime p) (lo : 11≤p) (ps : 0<s) (ph : 0<H) (pd : 0<d)
    (g : Arm (p/3) p ((s:Rat)*d) ((H:Rat)*d)) : Suitable s H := by
  have c := counts hp lo
  refine ⟨ps,ph,narrow c ps ph pd g,?_,?_,noY hp lo ps ph pd g,noY hp lo ph ps pd (swapArm g)⟩
  · have := narrow c ph ps pd (swapArm g);grind
  intro u l e
  apply noTriangle hp lo ((u:Rat)*d) (Rat.mul_pos (castPos l) pd)
  have z := (lengths c g).1
  have t := congrArg (fun i : Int => (i:Rat)) e
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at t
  have w := congrArg (fun r : Rat => r*d^2*p) t
  dsimp only at w;grind
#print axioms suitable
end Three.Grid
