import Plus.StepArmFour
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet
variable {ps : List Box} {t : Int} {n : Nat}

def Along (ps : List Box) (t : Int) := ∀ p∈ps,p.f≤t ∨ t≤p.e
def Slant (ps : List Box) (w h : Int) :=
  ∃ t,0<t ∧ t<w+h ∧ Along ps t

def cap (w _h t : Int) : Box := ⟨0,min w t,0,t,0,t⟩

theorem belowCap (G : Part s k (tile w h 0) ps) (y : Along ps t) (a : 0<t) (b : t≤h) :
    ∃ xs, xs.Sublist ps ∧ Part s k (cap w h t) xs := by
  have u := G.valid
  simp only [tile,Box.ok] at u
  apply subregion G (by simp only [cap,Box.ok];omega)
  · intro c m;simp only [cap,tile,Box.has] at m ⊢;omega
  intro p i c e x z g
  have d := y p i
  have n := subset G i e z
  have := e.low;have := e.high
  simp only [cap,tile,Box.has] at x z g n ⊢;omega

theorem capArea (l : w≤t) : (cap w h t).area=w*(2*t-w) := by
  simp only [cap,Box.area,Int.min_eq_left l];grind

theorem capSmall (l : t≤w) : (cap w h t).area=t^2 := by
  simp only [cap,Box.area,Int.min_eq_right l];grind

theorem capPos (a : 0<t) (w0 : 0<w) : 0<(cap w h t).area := by
  rcases Int.le_total w t with l|l
  · rw [capArea l];exact Int.mul_pos w0 (by omega)
  rw [capSmall l,Int.pow_succ,Int.pow_one];exact Int.mul_pos a a

theorem weightBound (G : Part s k (cap w h t) ps) (z : 0<s) (l : 11≤k) (w0 : 0<w)
    (a : 0<t) (b : 2*t≤w+h) (o : w≤h) (m : (k:Int)*(w*h)=3*n*s^2) :
    0<ps.length ∧ 2*ps.length≤n := by
  have u : (cap w h t).area≤w*h := by
    rcases Int.le_total w t with u|u
    · rw [capArea u];exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [capSmall u,Int.pow_succ,Int.pow_one]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right u (by omega))
      (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  have g := Int.mul_le_mul_of_nonneg_left u (show (0:Int)≤k by omega)
  have j := G.weightOf
  unfold Junction.weight at j
  have d := Int.mul_pos z z
  have c := Int.mul_pos (show (0:Int)<k by omega) (capPos (h:=h) a w0)
  have y : 0<(ps.length:Int) := Int.lt_of_mul_lt_mul_left (a:=6*s^2) (by grind) (by grind)
  have x : 2*(ps.length:Int)≤n := Int.le_of_mul_le_mul_left (a:=3*s^2) (by grind) (by grind)
  omega

theorem noTriangleMass (hp : IsPrime k) (big : 11≤k) (a : 0<t) (z : 0<s)
    (f : 0<n) (u : n<k) (e : (k:Int)*t^2=6*n*s^2) : False := by
  have y := castPos z
  let b := (t:Rat)/s
  have g : b*s=t := Rat.div_mul_cancel (by grind)
  apply Trap.noTriangle hp big
  refine ⟨n,b,f,u,small y (by have := castPos a;grind),?_⟩
  have v := congrArg (fun x : Int => (x:Rat)) e
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,Rat.intCast_natCast,←g] at v
  apply canc (Rat.mul_pos y y);grind

end Arm05
