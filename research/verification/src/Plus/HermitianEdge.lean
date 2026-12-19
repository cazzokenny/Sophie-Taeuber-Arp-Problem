import Plus.HermitianPlane
open Orientation.Four
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {h k l : H K} {a b c d e f : K}

theorem strictLine {x w i j : K} (p : 0<x) (q : x<w) (m : a≠0)
    (b : i≤e ∧ e≤j) (t : i≤a*w+e ∧ a*w+e≤j) : i<a*x+e ∧ a*x+e<j := by
  by_cases l : 0<a
  · have := OrderedRing.mul_lt_mul_of_pos_left p l
    have := OrderedRing.mul_lt_mul_of_pos_left q l
    grind
  have r : 0< -a := by grind
  have := OrderedRing.mul_lt_mul_of_pos_left p r
  have := OrderedRing.mul_lt_mul_of_pos_left q r
  grind

theorem band {x i j : K} (w : i<a*x+e ∧ a*x+e<j) :
    around (fun u => i≤a*u+e ∧ a*u+e≤j) x := by
  have g := linearAround (show 0<a*x+(e-i) by grind)
  have h := linearAround (show 0< -a*x+(j-e) by grind)
  obtain ⟨s,t,p,q,z⟩ := interAround g h
  refine ⟨s,t,p,q,?_⟩
  intro u l r;have := z u l r;grind

/-- An interior point of a nontrivial horizontal edge cannot land strictly
inside all three strips. No permutation of the grid is assumed. -/
theorem axis (p : h.Reduced) (m : Match h k a b c d) :
    a=0 ∨ b=0 ∨ a+b=0 := by
  obtain ⟨_,e,f,g⟩ := m
  let w := h.s-h.u+h.v
  have r := p.tile
  have pos : 0<w := by unfold H.Reduced at p;unfold w;grind
  obtain ⟨x,l,t⟩ := between pos
  have s := (g 0 h.t).mp (by unfold region;unfold H.Tile H.Pos at r;grind)
  have q := (g w h.t).mp (by unfold region;unfold w;unfold H.Tile H.Pos at r;grind)
  by_cases i : a=0
  · exact .inl i
  by_cases j : b=0
  · exact .inr (.inl j)
  by_cases z : a+b=0
  · exact .inr (.inr z)
  unfold region at s q
  have s1 := strictLine (e:=c*h.t+e) (i:=0) (j:=k.s) l t i (by grind) (by grind)
  have s2 := strictLine (e:=d*h.t+f) (i:=0) (j:=k.t) l t j (by grind) (by grind)
  have s3 := strictLine (e:=(c+d)*h.t+e+f) (i:=k.u+k.v) (j:=k.s+k.t-k.u+k.v)
    l t z (by grind) (by grind)
  have y1 := band (show 0<c*h.t+(a*x+e) ∧ c*h.t+(a*x+e)<k.s by grind)
  have y2 := band (show 0<d*h.t+(b*x+f) ∧ d*h.t+(b*x+f)<k.t by grind)
  have y3 := band (show k.u+k.v<(c+d)*h.t+((a+b)*x+e+f) ∧ (c+d)*h.t+((a+b)*x+e+f)<k.s+k.t-k.u+k.v by grind)
  obtain ⟨A,B,u,v,r'⟩ := interAround (interAround y1 y2) y3
  obtain ⟨y,y1',y2'⟩ := between v
  have := r' y (by grind) y2'
  have n := (g x y).mpr (by unfold region;grind)
  unfold region at n;grind

theorem H.Tile.st (p : h.Tile) : h.swap.Tile := by
  have d := (Cong.st h).rel.det
  unfold H.Tile H.Pos at *
  rw [d];simp only [H.swap];grind
theorem H.Tile.tr (p : h.Tile) : h.third.Tile := by
  have d := (Cong.tr h).rel.det
  have s : 0<h.third.s := p.1.1
  have t := posT (h:=h.third) ⟨s,by rw [d];exact p.1.2⟩
  unfold H.Tile H.Pos at *
  rw [d];simp only [H.third,H.r] at *;grind
theorem H.Tile.half (p : h.Tile) : h.conj.Tile := by
  have d := (Cong.half h).rel.det
  unfold H.Tile H.Pos at *
  rw [d];simp only [H.conj];grind
end Shape24
