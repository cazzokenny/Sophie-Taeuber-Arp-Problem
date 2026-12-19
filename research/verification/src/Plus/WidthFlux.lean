import Plus.WidthSlots
open Mixed
namespace Drift
open Dir
set_option maxHeartbeats 1800000

theorem two (u v w : Rat) (a : 0≤u+w) (b : 0≤u-w)
    (c : 0≤v+w) (d : 0≤v-w) : w^2≤u*v := by
  have := Rat.mul_nonneg a d
  have := Rat.mul_nonneg b c
  grind

variable {s : V Rat}
theorem magnitude (h : valid s) : 2*s.v^2 ≤ Q s ∧ s.x*(s.y+s.z)≤Q s := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have := two _ _ _ a b c d
  have := two _ _ _ c d e f
  have := two _ _ _ e f a b
  unfold Q;grind

theorem outgoing (h : valid s) :
    2*L s*(s.y+s.z-s.v) ≤ 3*Q s := by
  have j := (magnitude h).2
  obtain ⟨a,b,c,d,e,f⟩ := h
  by_cases k : 0≤s.v
  · have := Rat.mul_nonneg d f
    have := Rat.mul_nonneg b k
    have := Rat.mul_nonneg a (show 0≤s.y+s.z-s.v by grind)
    unfold Q L at *;grind
  have := Rat.mul_nonneg (show 0≤ -s.v by grind) (show 0≤s.y+s.z-s.v by grind)
  have := Rat.mul_nonneg (show 0≤s.x by grind) (show 0≤s.y+s.z+2*s.v by grind)
  unfold L;grind

variable {t : Six Rat} {N : Dir → Six Rat}
theorem oneEdge (h : Complete t N) (i : Dir) :
    2*get (C t) i*(sum (N i)-sum t)≤3*area t := by
  obtain ⟨a,b,c,_⟩ := slots t i h.good
  obtain ⟨d,e,f,g⟩ := slots (N i) (opp i) (h.valid i)
  have q := commonLength h.toJunctions i
  have l : 2*get (C t) i≤sum t := by unfold valid at a;unfold L at b;grind
  have m := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (h.strict i))
  have w := outgoing d
  rw [e,←q] at w
  rw [h.equal i] at g
  have k := congrArg (fun x : Rat => get (C t) i*x) f
  rw [←q] at e
  have u := congrArg (fun x : Rat => get (C t) i*x) e
  dsimp only [L] at k u
  grind

theorem atCentre (h : Complete t N) (i : Dir) : D t (N i)≤9*area t := by
  have w := perimeterSum h.toJunctions
  have p := h.cost a; have q := h.cost b; have r := h.cost c
  have s := h.cost d; have u := h.cost e; have v := h.cost f
  have k : weighted t (fun j => sum (N j)-sum t)≤9*area t := by
    have p1 := oneEdge h a;have p2 := oneEdge h b;have p3 := oneEdge h c
    have p4 := oneEdge h d;have p5 := oneEdge h e;have p6 := oneEdge h f
    simp only [weighted,dot,get] at *;grind
  rw [←w] at k
  cases i <;> grind

theorem turnBound (h : Complete t N) (i : Dir) : D t (turn (N i)) ≤ 10*area t := by
  obtain ⟨p,_,_,q⟩ := slots t i h.good
  obtain ⟨r,_,_,s⟩ := slots (N i) (opp i) (h.valid i)
  rw [h.equal i] at s
  have u := (magnitude p).1;have v := (magnitude r).1
  rw [(distanceTurn t (N i) i (h.equal i)).2]
  have k := atCentre h i
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=(localZ t i).v+(localZ (N i) (opp i)).v)
  grind
#print axioms turnBound
end Drift
