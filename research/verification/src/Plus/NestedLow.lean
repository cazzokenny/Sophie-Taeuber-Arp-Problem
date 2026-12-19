import Plus.Monic
open Poly Peel
namespace Junction
set_option maxHeartbeats 1200000
theorem multiples {p r : Int} (a : 0<r) (b : r<4*p) (d : p∣r) :
    r=p ∨ r=2*p ∨ r=3*p := by
  obtain ⟨n,rfl⟩ := d
  have u := Int.mul_le_mul_of_nonneg_left (a:=n) (b:=0) (c:=p)
  have v := Int.mul_le_mul_of_nonneg_left (a:=4) (b:=n) (c:=p)
  have lo : 0<n := by
    by_cases g : n≤0
    · have := u g (by omega : 0≤p);grind
    omega
  have hi : n<4 := by
    by_cases g : 4≤n
    · have := v g (by omega : 0≤p);grind
    omega
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with e|e|e <;> rw [e] <;> omega

variable {p i j m : Nat} {x y : Rat}
theorem low (hp : IsPrime p) (big : 11≤p) (ma : 0<m) (mb : 3*m<p)
    (hx : 0<x) (xx : x<1) (hy : 0<y) (yy : y<p)
    (f : 3*j=x*y)
    (g : 6*i*(p:Rat)=2*(2*p-3*m-y)*(p-y+p*x)-(p-y)^2) : False := by
  have a := congrArg (fun t : Rat => t*y) g
  have b := congrArg (fun t : Rat => t*(2*p-3*m-y)*p) f
  dsimp only at a b
  obtain ⟨l,e,d⟩ := monic hp hy (2*(2*p-3*m)) (p+6*(i+j)-2*(2*p-3*m))
    (-6*(2*p-3*m)*j) (by
      simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_neg,Rat.intCast_add,
        Rat.intCast_natCast,Rat.intCast_ofNat];grind)
  subst y
  have hl := Rat.natCast_pos.mp hy
  have lh := Rat.natCast_lt_natCast.mp yy
  have nd := nondiv hl lh
  have z := multiples (by omega) (by omega) (d.resolve_left nd)
  have n3 := hp.2 3 (by omega) (by omega)
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have main := smallX hp nd (by omega) hl hx xx (j:=j) (by grind)
  rcases z with u|u|u
  · omega
  · have e : (l:Rat)=2*p-6*m := by
      have t := congrArg (fun v : Int => (v:Rat)) (show (l:Int)=2*p-6*m by omega)
      simpa only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat] using t
    rw [e] at f g
    have w : (p:Rat)*2*x=6*i+p-6*m+3*j := by
      have t := congrArg (fun v : Rat => v*p) f;dsimp only at t
      exact canc P (by grind)
    exact main _ (show 6*p*x=(↑(3*(6*i+p-6*m+3*j):Int):Rat) by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat];grind)
  · have e : (l:Rat)=p-6*m := by
      have t := congrArg (fun v : Int => (v:Rat)) (show (l:Int)=p-6*m by omega)
      simpa only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat] using t
    rw [e] at f g
    have w : (p:Rat)*3*x=6*i-12*m+3*j := by
      have t := congrArg (fun v : Rat => v*p) f;dsimp only at t
      exact canc P (by grind)
    exact main _ (show 6*p*x=(↑(2*(6*i-12*m+3*j):Int):Rat) by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat];grind)
end Junction
