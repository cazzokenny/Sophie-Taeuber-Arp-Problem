import Plus.Separated
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1200000
variable {p D k : Nat} {δ t b z r : Rat}

theorem shortPole {m : Nat} {x : Rat} (l : 0<m) (h : m<p) (e : (p:Rat)*x=m) : ¬O p x := by
  intro a
  have v := O.divides a e (show p^1∣p by simp)
  rw [Nat.pow_one] at v
  exact Junction.nondiv l h v

theorem incompatible (hp : IsPrime p) (u : 0<D) (v : D<p)
    (s : (p:Rat)*δ=D) (l : 0<t) (h : t<1)
    (w : tests t b (-(k:Rat)-δ*(1-t)) (δ*t) z r) : False := by
  have dp := Rat.natCast_pos.mpr u
  have pp := Rat.natCast_pos.mpr (show 0<p by omega)
  have dt := Rat.mul_pos dp l
  have ht := Rat.mul_lt_mul_of_pos_left h dp
  obtain ⟨a,f⟩ := whole dt (control s w)
  have ha : 0<a := Rat.natCast_pos.mp (by rw [←f];exact dt)
  have da : a<D := Rat.natCast_lt_natCast.mp (by rw [←f];grind)
  have e := shortPole (x:=δ*t) ha (by omega : a<p) (by rw [←f,←s];grind)
  have y : (p:Rat)*(δ*(1-t))=↑(D-a:Nat) := by
    have g := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel (by omega : a≤D))
    dsimp only at g;rw [Rat.natCast_add] at g
    rw [←f,←s] at g;grind
  have j := shortPole (by omega : 0<D-a) (by omega : D-a<p) y
  have m : ¬ball p 0 t := by
    intro a
    apply e
    apply ((O.natural p D).mul a).change
    apply canc pp;rw [←s];have := Rat.div_mul_cancel (a:=t-0) (show (p:Rat)≠0 by grind)
    grind
  have n : ¬ball p t 1 := by
    intro a
    apply j
    apply ((O.natural p D).mul a).change
    apply canc pp;rw [←s];have := Rat.div_mul_cancel (a:=1-t) (show (p:Rat)≠0 by grind)
    grind
  rcases distinct hp w m n with f|f
  · exact j ((f.add (O.natural p k)).neg.change (by grind))
  exact e f
#print axioms incompatible
end Thin
