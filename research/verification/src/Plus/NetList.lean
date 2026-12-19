import Plus.NetFive
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {cs : List Graph} {ps : List Box}
def Regular (c : Graph) := Clean c ∧ NoTriangle c
def Shapes (c : Graph) (n : Nat) := (n=4 ∧ DoubleY c) ∨ (n=5 ∧ (Path3 c ∨ Cycle4 c))
def Listed (c : Graph) (n : Nat) :=
  (n=4 ∧ DoubleY c) ∨ (n=5 ∧ (Mixed c ∨ Path3 c ∨ Cycle4 c))

theorem smallGraph (g : Placed p c) (ang : ∀v∈c.nodes,star (c.wall v))
    (t : Regular c) (u : c.cost≤4) : Shapes c (c.cost+1).toNat := by
  have a := threeSpokes g ang t.1.1
  have b := atLeastTwo g t.1 ang
  have l := degreeBound g;unfold Graph.g at l
  have w : c.cost=c.e+c.r-c.nodes.length := by rw [Graph.cost,partition]
  have d : c.nodes.length=2 ∨ c.nodes.length=3 ∨ c.nodes.length=4 ∨ c.nodes.length=5 := by omega
  rcases d with f|f|f|f
  · obtain ⟨v,k⟩ := twoNodes g t.1 ang f
    exact .inl ⟨by omega,v⟩
  · obtain ⟨a,x,y,s,h,i,j,k⟩ := pathEdges g t.2 f (by omega)
    have z (v : V) (m : v∈[a,x,y]) : c.deg v=3 := by
      have n := s.mem_iff.mpr m;have := degSlack g n;have := leastDegree g n;omega
    exact .inr ⟨by omega,.inl ⟨a,x,y,s,h,i,j,z a (by simp),z x (by simp),z y (by simp)⟩⟩
  · obtain ⟨a,x,y,b,s,k,h,i,j,r,t,u⟩ := dense4 g t.2 f (by omega)
    have z (v : V) (m : v∈[a,x,y,b]) : c.deg v=3 := by
      have n := s.mem_iff.mpr m;have := degSlack g n;have := leastDegree g n;omega
    exact .inr ⟨by omega,.inr ⟨a,x,y,b,s,i,j,r,t,h,u,z a (by simp),z x (by simp),
      z b (by simp),z y (by simp)⟩⟩
  exact (excludeFive g t.2 ang f (by omega) (by omega)).elim

theorem minCost (a : Atlas p ps cs) (m : c∈cs) (h : Clean c) : 3≤c.cost := by
  have g := a.placed _ m
  have k := fun v n => a.angular m (v:=v) n
  have := atLeastTwo g h k
  have := threeSpokes g k h.1
  have := degreeBound g
  rw [costEq];omega

theorem costFloor (z : ∀c∈cs,3≤c.cost) : 3*(cs.length:Int)≤tot cs Graph.cost := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.forall_mem_cons] at z;have := ih z.2;simp;omega
theorem componentLimit (a : Atlas p ps cs) (h : ∀c∈cs,Clean c) :
    1+3*(cs.length:Int)≤ps.length := by
  rw [regionCount a];have := costFloor (fun _ m => minCost a m (h _ m));omega

theorem oneGraph (a : Atlas p ps cs) (h : ∀c∈cs,Clean c)
    (u : 2≤ps.length) (f : ps.length≤5) : ∃c,cs=[c] := by
  have b := componentLimit a h
  have t := regionCount a
  cases cs with
  | nil => simp at t;omega
  | cons c l =>
    have e : l.length=0 := by simp at b;omega
    exact ⟨c,by rw [List.eq_nil_of_length_eq_zero e]⟩

/-- The stronger version anticipates the elimination of the mixed tree
    in the proof of Study 05, Corollary 17. -/
theorem sharpened (a : Atlas p ps cs) (h : ∀c∈cs,Regular c)
    (u : 2≤ps.length) (f : ps.length≤5) :
    ∃c,cs=[c] ∧ Shapes c ps.length := by
  obtain ⟨c,rfl⟩ := oneGraph a (fun c m => (h c m).1) u f
  have e := regionCount a;simp at e
  have b := smallGraph (a.placed c List.mem_cons_self) (fun v => a.angular List.mem_cons_self)
    (h _ List.mem_cons_self) (by omega)
  exact ⟨c,rfl,by rw [show ps.length=(c.cost+1).toNat by omega];exact b⟩

/-- Studies 04.07 and 05.16, including the degree data. -/
theorem graphList (a : Atlas p ps cs) (h : ∀c∈cs,Regular c)
    (u : 2≤ps.length) (f : ps.length≤5) :
    ∃c,cs=[c] ∧ Listed c ps.length := by
  obtain ⟨c,j,k⟩ := sharpened a h u f
  exact ⟨c,j,by unfold Listed;unfold Shapes at k;grind⟩

end Net45
