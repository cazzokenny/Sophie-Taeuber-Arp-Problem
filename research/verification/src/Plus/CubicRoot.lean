import Plus.CubicDen
namespace Three
set_option maxHeartbeats 2300000

theorem only {R : Rat} (lo : 9≤13*R) (hi : R<1) {t : Int} (eq : Eqn R t) : t=7 := by
  unfold Eqn at eq
  by_cases l : t≤ -3
  · have l' : (t:Rat)≤ -3 := by
      have := Rat.intCast_le_intCast.mpr l;simpa using this
    have u := Rat.mul_nonneg (show 0≤ -(t:Rat) by grind) (show 0≤ -(t:Rat) by grind)
    have a := Rat.mul_nonneg (show 0≤ -(t:Rat)-3 by grind)
      (show 0≤2*(t:Rat)^2-18*t+27 by grind)
    have b := Rat.mul_pos (show 0<1-R by grind) (show 0<3-(t:Rat) by grind)
    grind
  by_cases r : 8≤t
  · have r' : 8≤(t:Rat) := by
      have := Rat.intCast_le_intCast.mpr r;simpa using this
    have u := Rat.mul_nonneg (show 0≤ (t:Rat)-8 by grind) (show 0≤ (t:Rat)-8 by grind)
    have a := Rat.mul_nonneg (show 0≤ (t:Rat)+3 by grind)
      (show 0≤2*(t:Rat)^2-18*t+27 by grind)
    have b := Rat.mul_pos (show 0<1-R by grind) (show 0<(t:Rat)-3 by grind)
    grind
  have j : t= -2 ∨ t= -1 ∨ t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Rat.intCast_neg,Rat.intCast_ofNat] at eq
  all_goals grind

theorem noReciprocal {R z : Rat} (h : Admissible R) (lo : 9≤13*R) (hi : R<1)
    (eq : Eqn R z) : False := by
  obtain ⟨t,rfl⟩ := integral h eq
  rw [only lo hi eq] at eq
  obtain ⟨p,x,op,rfl⟩ := h.1
  apply parity (u:=49) (v:=27*p) rfl (Peel.oddmul _ _ rfl op) (2*x)
  unfold Eqn at eq
  simp only [Rat.intCast_mul,Rat.intCast_ofNat] at eq ⊢
  grind

theorem noRoot {R : Rat} (h : Admissible R) (lo : 9≤13*R) (hi : R<1) (r : Rat) :
    3*R*r^2*(1-r)≠2*(1-2*r) := by
  intro e
  have hr : r≠0 := by intro w;rw [w] at e;grind
  let z : Rat := 3/r
  have u : z*r=3 := Rat.div_mul_cancel hr
  apply noReciprocal (z:=z) h lo hi
  unfold Eqn
  have a := congrArg (fun t : Rat => t*z^3) e;dsimp only at a
  grind
#print axioms noRoot
end Three
