import Plus.Work69Place
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Junction

def Range (k : Nat) := 7≤k ∧ k≤9

/-- A reduced side a/b has b² dividing k. The strict bound matters
at k=8, where the extremal side 3/2 has mass three. -/
theorem shortTable {a b m : Nat} (u : Range k) (l : 0<b) (d : b^2∣k)
    (h : 0<a) (e : 2*a<3*b) (w : k*a^2=6*m*b^2) : False := by
  obtain ⟨lo,hi⟩ := u
  have y := Nat.le_of_dvd (by omega : 0<k) d
  have g : b≤3 := by
    apply Classical.byContradiction
    intro f
    have := Nat.mul_le_mul (by omega : 4≤b) (by omega : 4≤b)
    rw [Nat.pow_two] at y
    omega
  rcases (show b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl <;>
    rcases (show a=1 ∨ a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl|rfl <;>
    simp only [Nat.pow_two] at w d <;> omega

theorem shortSquare {x : Rat} {m : Nat} (u : Range k)
    (l : 0<x) (r : 2*x<3) (w : (k:Rat)*x^2=6*m) : False := by
  obtain ⟨a,b,p,d,f⟩ := squareDen (k:=k) (i:=6*m) (Rat.le_of_lt l) (by norm_cast at *)
  have g := Rat.natCast_pos.mpr p
  have z := Rat.mul_pos l g
  rw [f] at z
  have j := Rat.mul_lt_mul_of_pos_right r g
  have e : 2*(a:Rat)<3*b := by grind
  have y := congrArg (fun t : Rat => t*b^2) w
  have h : (k:Rat)*a^2=6*m*b^2 := by dsimp only at y;rw [←f];grind
  exact shortTable u p d (Rat.natCast_pos.mp z) (by exact_mod_cast e) (by exact_mod_cast h)

theorem shortMass {t : Int} {m : Nat} (u : Range k) (p : 0<s)
    (l : 0<t) (r : 2*t<3*s) (w : (k:Int)*t^2=6*m*s^2) : False := by
  have z := Rat.intCast_pos.mpr p
  let x := (t:Rat)/s
  have f : x*s=t := Rat.div_mul_cancel (by grind)
  have h := Rat.intCast_pos.mpr l
  have j : 2*(t:Rat)<3*s := by exact_mod_cast r
  apply shortSquare (x:=x) (m:=m) u (Peel.small z (by grind)) (Peel.small z (by grind))
  have y := congrArg (fun n : Int => (n:Rat)) w
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,Rat.intCast_natCast,←f] at y
  apply Peel.canc (Rat.mul_pos z z)
  grind

end Floor69
