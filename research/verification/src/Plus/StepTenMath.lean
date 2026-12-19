import Plus.StepQuadResult
open Poly Peel Junction HalfNet Arm05 
open Few (SepX SepY SepZ Part Central)
namespace Ten04
set_option maxHeartbeats 4000000
variable {p q r : Box} {s w h t : Int} {ps qs : List Box} {v : V} {i j : Nat}

theorem free10 : Free 10 := by
  intro b q
  have y := Nat.le_of_dvd (by decide : 0<10) q
  have z : b<4 := by
    apply Classical.byContradiction;intro h
    have g := Nat.mul_le_mul (show 4≤b by omega) (show 4≤b by omega)
    rw [Nat.pow_two] at y
    omega
  rcases (show b≤1 ∨ b=2 ∨ b=3 by omega) with t|rfl|rfl
  · exact t
  · exact False.elim ((by decide : ¬(2:Nat)^2∣10) q)
  exact False.elim ((by decide : ¬(3:Nat)^2∣10) q)

/-- A proper aggregate of weights 1 to 9 cannot be a triangle. -/
theorem noSquareRat {x : Rat} (h : 0<i) (u : i<10) (y : 0≤x)
    (e : 10*x^2=6*i) : False := by
  obtain ⟨a,b,v,z,q⟩ := squareDen (k:=10) (i:=6*i) y (by norm_cast at *)
  have := free10 b z
  rw [show b=1 by omega] at q
  have d : x=a := by simpa using q
  have E : 10*a^2=6*i := by rw [d] at e;exact_mod_cast e
  have l : a<3 := by
    apply Classical.byContradiction;intro t
    have := Nat.mul_le_mul (show 3≤a by omega) (show 3≤a by omega)
    rw [Nat.pow_two] at E
    omega
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> norm_cast at E <;> omega

theorem noSquareMass (z : 0<s) (h : 0<i) (u : i<10) (e : 10*t^2=6*i*s^2) : False := by
  have y := castPos z
  have A {x : Int} (l : 0≤x) (d : 10*x^2=6*i*s^2) : False := by
    let r := (x:Rat)/s
    have b : r*s=x := Rat.div_mul_cancel (by grind)
    have c := Rat.intCast_nonneg.mpr l
    apply noSquareRat (x:=r) h u (Rat.le_of_mul_le_mul_right (by grind) y)
    have m := congrArg (fun n : Int => (n:Rat)) d
    simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,Rat.intCast_natCast,←b] at m
    apply canc (Rat.mul_pos y y);grind
  by_cases l : 0≤t
  · exact A l e
  exact A (x:=-t) (by omega) (by grind)

theorem noSquare (g : Part s 10 q ps) (z : 0<s) (p : Box) (m : p∈ps) (x : Int) :
    p.area≠x^2 := by
  intro r
  have e := g.areas _ m
  unfold weight at e
  apply noSquareMass (i:=1) (t:=x) z (by decide) (by decide)
  rw [←r];norm_cast at e ⊢

theorem free1 : Free 1 := by
  intro n j
  have y := Nat.le_of_dvd (by decide : 0<1) j
  have z := Nat.mul_le_mul (show 1≤n ∨ n=0 by omega |>.resolve_right (by
    intro e;subst n;simp at j)) (Nat.le_refl n)
  rw [Nat.pow_two] at y;omega

theorem nonroot {x : Rat} (l : 0<x) (r : x<9)
    (h : x^2*(9-x)=60*(9*(j:Rat)-((i:Rat)+j)*x)) : False := by
  obtain ⟨a,b,c,d⟩ := Trap.denominator (k:=1) (m:=9) (i:=-60*((i:Int)+j)) (j:=540*(j:Int))
    l (by norm_cast) free1 (by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_ofNat,
        Rat.intCast_natCast,Rat.natCast_ofNat];grind)
  have e : (a:Int)^2*(9-(a:Int))=60*(9*(j:Int)-((i:Int)+j)*a) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat,
      Rat.intCast_natCast,←d,h]
  rcases (show a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_cast at e <;> omega

end Ten04
