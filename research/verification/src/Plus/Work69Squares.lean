import Plus.Work69Orders
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Crown69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Ring65 Gate66

theorem squareRatio {m : Nat} {x : Rat} (g : 0<m) (l : m≤5)
    (p : 0≤x) (e : 9*x^2=6*m) : False := by
  obtain ⟨a,b,h,w,k⟩ := Junction.squareDen (k:=9) (i:=6*m) p (by norm_cast at *)
  have y := congrArg (fun u : Rat => u*b^2) e
  have z : 9*(a:Rat)^2=6*m*b^2 := by dsimp only at y;rw [←k];grind
  have d : 9*a^2=6*m*b^2 := by exact_mod_cast z
  have v := Nat.le_of_dvd (by decide : 0<9) w
  have hi := Nat.mul_le_mul (by omega : 6*m≤30) v
  have sz : a≤5 ∧ b≤3 := by
    have fa : a≤5 := by
      apply Classical.byContradiction;intro no
      have := Nat.mul_le_mul (by omega : 6≤a) (by omega : 6≤a)
      rw [Nat.pow_two] at d
      omega
    have fb : b≤3 := by
      apply Classical.byContradiction;intro no
      have := Nat.mul_le_mul (by omega : 4≤b) (by omega : 4≤b)
      rw [Nat.pow_two] at v;omega
    exact ⟨fa,fb⟩
  rcases (show b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl <;>
    rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.pow_two] at d w <;> omega

theorem noSquare {m : Nat} {a x : Int} (u : 0<s) (v : m≤5)
    (h : Fee s 9 m a) (e : a=x^2) : False := by
  have p := Rat.intCast_pos.mpr u
  let y := (x:Rat)/s
  have b : y*s=x := Rat.div_mul_cancel (by grind)
  have z := h.2.2
  rw [e] at z
  have f := congrArg (fun n : Int => (n:Rat)) z
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,Rat.intCast_natCast,←b] at f
  have r : 9*y^2=6*m := by apply Peel.canc (Rat.mul_pos p p);change 9*(y*s)^2=6*(m:Rat)*s^2 at f;grind
  by_cases q : 0≤y
  · exact squareRatio h.1 v q r
  exact squareRatio (x:=-y) h.1 v (by grind) (by grind)

end Crown69
