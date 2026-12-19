import ReadCoordinates
open System75 Search74 Turn73 Mixed
namespace Linear78
set_option maxHeartbeats 2100000

variable {k r i : Nat} {s d : Int} {P : Positions} {x b : Six Rat}

def lift6 (a : Hex) : Six Rat := ⟨a.a,a.b,a.c,a.d,a.e,a.f⟩

theorem liftEdge (a : Hex) : lift6 (edge a)=C (lift6 a) := by
  simp only [lift6,edge,C,Rat.intCast_sub,Rat.intCast_add]

theorem liftDot (a b : Hex) : (prod6 a b:Rat)=dot (lift6 a) (lift6 b) := by
  simp only [lift6,prod6,dot,Rat.intCast_add,Rat.intCast_mul]

theorem liftArea (a : Hex) : (prod6 (edge a) a:Rat)=area (lift6 a) := by
  rw [liftDot,liftEdge];rfl

theorem evalTangent (s : Int) (P : Positions) (i : Nat) (p : Hex) (t u : Int)
    (z : 0<s) :
    (1/(s:Rat))*(eval s (coords P) (tangent (sites (P.map Prod.fst)) i p t u):Rat)=
      (u:Rat)*dot (C (lift6 p)) (Bvec s P i)-t := by
  have e := (unitScale z).2
  rw [←liftEdge]
  simp only [tangent,sum6,valSub,valTimes,valPlus,valFixed,valUpper,
    Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_add,lift6,dot,Bvec,unitSix,code]
  grind

theorem tangentBound {p : Hex} {t u : Int} (b0 : ModelRows k x b) (h : tangentOK k p t u=true) :
    0≤(u:Rat)*dot (C (lift6 p)) b-t := by
  simp only [tangentOK,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,j,z,e⟩ := h
  apply b0.tangent
  · rw [←liftEdge]
    simp only [lift6,sides,Rat.intCast_nonneg]
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  · rw [←liftArea];exact Rat.intCast_pos.mpr j
  · exact Rat.intCast_pos.mpr z
  have a := Rat.intCast_le_intCast.mpr e
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_pow,Rat.intCast_ofNat,liftArea] at a
  exact a

theorem atScale {a : Int} (z : 0<s) (l : 0≤(1/(s:Rat))*(a:Rat)) : 0≤a := by
  have w := (unitScale z).1
  apply Rat.intCast_nonneg.mp
  exact Rat.le_of_mul_le_mul_left (by simpa using l) w

theorem tangentValid {p : Hex} {t u : Int} (z : 0<s)
    (g : ModelRows k x (Bvec s P i)) (h : tangentOK k p t u=true) :
    0≤eval s (coords P) (tangent (sites (P.map Prod.fst)) i p t u) := by
  apply atScale z
  rw [evalTangent _ _ _ _ _ _ z]
  exact tangentBound g h

/-- Twice the product of adjacent widths bounds the area.
Every enclosing width is at most two in normalized coordinates. -/
theorem widthBound (g : ModelRows k x b) (j : Drift.Dir) :
    3≤2*(k:Rat)*Drift.width j b := by
  have h := Screen.rectangle x j
  have q := Lean.Grind.OrderedRing.sq_nonneg (a:=Drift.get (C x) (Drift.nxt (Drift.nxt j)))
  have w := Lean.Grind.OrderedRing.sq_nonneg (a:=Drift.get (C x) (Drift.opp (Drift.nxt (Drift.nxt j))))
  have t : area x≤2*Drift.width j x*Drift.width (Drift.nxt j) x := by grind
  have upper : Drift.width j x≤Drift.width j b ∧ Drift.width (Drift.nxt j) x≤2 := by
    have l := g.lower
    have o := g.upper
    simp only [below,Screen.ones] at l o
    cases j <;> simp only [Drift.width,Drift.get,Drift.opp,Drift.nxt] <;> grind
  have e := Rat.mul_le_mul_of_nonneg_left upper.2 (Screen.spanNonneg g.polygon j)
  have b0 : area x≤4*Drift.width j b := by grind
  have n := Rat.mul_le_mul_of_nonneg_left b0 (show 0≤(k:Rat) from Rat.natCast_nonneg)
  have := g.equalArea;grind

theorem spanValid (z : 0<s) (g : ModelRows k x (Bvec s P i)) (h : d=0 ∨ d=1 ∨ d=2) :
    0≤eval s (coords P) (span k (sites (P.map Prod.fst)) i d) := by
  apply atScale z
  have e := (unitScale z).2
  have t : 3≤2*(k:Rat)*(1/(s:Rat)*bound s P i d+1/(s:Rat)*bound s P i (d+3)) := by
    rcases h with rfl|rfl|rfl
    · exact widthBound g .a
    · exact widthBound g .b
    · exact widthBound g .c
  simp only [span,valTimes,valSub,valPlus,valUpper,valFixed,Rat.intCast_add,
    Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_natCast]
  grind

#print axioms tangentValid
#print axioms spanValid
end Linear78
