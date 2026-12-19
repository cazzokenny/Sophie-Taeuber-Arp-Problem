import Plus.WidthSum
open Mixed
namespace Drift
open Dir
set_option maxHeartbeats 2000000
variable {t : Six Rat} {N : Dir → Six Rat} {A : Rat}

def H (t : Six Rat) := (C t).a-(C t).d

theorem commonCharts (t : Six Rat) (i : Dir) :
    localZ (turn t) (opp i)=localZ t i ∧
      slot (localZ t i)=get (C t) (opp i) ∧
      slot (localZ t i)-get (C t) i= -2*(localZ t i).v ∧
      slot (localZ t i)+get (C t) i=2*(localZ t i).x ∧
      (-2*(localZ t i).v)^2=(H t)^2 := by
  cases i <;> simp only [localZ,opp,turn,slot,C,get,nxt,prev,H] <;> grind

theorem edgeEnergy (h : Complete t N) (i : Dir) (ar : area t=2*A) :
    A*(H t)^2 ≤ D t (N i)*(2*A+(localZ t i).x^2) := by
  have s := h.equal i
  have q : area (turn (N i))=area t := by
    rw [←s];simp only [area,form,dot,C,turn];grind
  have d := (distanceTurn t (turn (N i)) i q).1
  rw [(commonCharts (N i) i).1,show turn (turn (N i))=N i by rfl] at d
  have v := (slots t i h.good).2.2.2
  have w := (slots (N i) i (h.valid i)).2.2.2
  have p := h.positive
  have l : 0<A := by grind
  have j := h.cost i
  have k := slotEstimate (A:=A) (by grind) (by grind) l d j
  obtain ⟨_,_,r,o,z⟩ := commonCharts t i
  rw [(commonCharts (N i) i).2.1,←commonLength h.toJunctions i,r,o] at k
  rw [←z]
  exact relax l j k

theorem meanPairs {s : V Rat} (v : valid s) (a : Q s=A) :
    0≤s.x ∧ 0≤s.y ∧ 0≤s.z ∧ s.x*s.y≤A ∧ s.y*s.z≤A ∧ s.z*s.x≤A := by
  obtain ⟨i,j,k,l,m,n⟩ := v
  have := two _ _ _ i j k l
  have := two _ _ _ k l m n
  have := two _ _ _ m n i j
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=s.v)
  unfold Q at a;grind

theorem meanCycle (t : Six Rat) :
   (localZ t b).x=(localZ t a).y ∧ (localZ t c).x=(localZ t a).z ∧
   (localZ t d).x=(localZ t a).x ∧ (localZ t e).x=(localZ t a).y ∧
   (localZ t f).x=(localZ t a).z := by
  simp only [localZ,C,get,nxt,prev,opp];grind

theorem lower (h : Complete t N) :
    2*(H t)^2 ≤ weighted t (fun i => sum (N i)-sum t) := by
  rw [←perimeterSum h.toJunctions]
  let A := Q (localZ t a)
  obtain ⟨k,_,_,l⟩ := slots t a h.good
  obtain ⟨p,q,r,u,v,w⟩ := meanPairs k rfl
  have o : 0<A := by have := h.positive;unfold A;grind
  obtain ⟨h1,h2,h3,h4,h5⟩ := meanCycle t
  have ma := edgeEnergy h a l;have mb := edgeEnergy h b l;have mc := edgeEnergy h c l
  have md := edgeEnergy h d l;have me := edgeEnergy h e l;have mf := edgeEnergy h f l
  rw [h1] at mb;rw [h2] at mc;rw [h3] at md;rw [h4] at me;rw [h5] at mf
  have i := triple o p q r u v w ma mb mc
  have j := triple o p q r u v w md me mf
  grind
#print axioms lower
end Drift
