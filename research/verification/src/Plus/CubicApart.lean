import Plus.CubicFrame
open Poly Peel
namespace Three
set_option maxHeartbeats 1900000
variable {p m : Nat}

theorem apart (h : Counts m p) :
    first m p=second m p ↔ p=11 := by
  have l := h.lower;have r := h.upper;have g := h.min
  by_cases t : m<7
  · rcases small h t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals decide +kernel
  have pp := Rat.natCast_pos.mpr (show 0<p by omega)
  have pm := Rat.natCast_pos.mpr (show 0<m by omega)
  have f := Rat.natCast_lt_natCast.mpr l
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at f
  have dl : 0<D m^2 := by
    have := (range m (by omega)).1
    by_cases y : 0<D m^2
    · exact y
    have := Rat.mul_nonneg (show 0≤(m:Rat) by grind) (show 0≤ -D m^2 by grind)
    grind
  have w := Rat.mul_pos (show 0<(p:Rat)-3*m by grind) (show 0<(p:Rat)+3*m by grind)
  constructor
  · intro eq
    unfold first second at eq
    rw [if_neg (by omega)] at eq
    have a := Rat.div_mul_cancel (a:=(p:Rat)*D m^2) (show (9:Rat)≠0 by decide)
    have b := Rat.div_mul_cancel (a:=((m:Rat)*D m)^2) (show (p:Rat)≠0 by grind)
    have c : (p:Rat)^2=9*(m:Rat)^2 := by
      apply canc dl
      calc
        _ = ((p:Rat)*D m^2/9*9)*p := by rw [a];grind
        _ = 9*(((m:Rat)*D m)^2/p*p) := by rw [eq];grind
        _ = _ := by rw [b];grind
    grind
  omega
#print axioms apart
end Three
