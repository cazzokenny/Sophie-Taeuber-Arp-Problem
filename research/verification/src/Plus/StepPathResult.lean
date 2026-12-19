import Plus.StepPathHub
open Poly hiding L R
open HalfNet HalfNet.D Net45 Narrow04
namespace Path04
set_option maxHeartbeats 3300000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}
variable {s a b e f : Int} {k : Nat} {ps qs : List Box} {F : Gates} {x y z : V} {i j : D}
variable {c : Graph} {cs : List Graph}

/-- The three-junction tree is impossible at ten even for the coarse
regions. The integer weights do not have to be equal to each other. -/
theorem noTree (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c)
    (g : Meter s 10 (gate ps)) : ¬Path3 c := by
  intro t
  obtain ⟨x,n,r,b⟩ := pathHub (a.placed _ m) t
  exact hubTen a m h r n g b

/-- The entire five-region alternative now consists of a single cycle. -/
theorem cycleOnly (u : Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c := by
  obtain ⟨v,c,e,t⟩ := fiveOnly u g b j a l f
  refine ⟨v,c,e,?_⟩
  rcases t with y|⟨rfl,t⟩
  · exact y
  rcases a with ⟨x,n,i,r,w⟩|a
  · exact ((clean u g).1 ⟨_,n,i,fun _ m z => r _ m (joinsGate j z),
        fun _ m z => w _ m (joinsGate j z)⟩).elim
  have m : c∈cs := by rw [e];simp
  have d := measuring b g.side (joinsPaid (Join20.equalOfPerfect g) b j l)
  exact (noTree a m (regular u g a j l m).1 d t).elim

theorem costFour (u : Index k) (g : Dissection s k ps) (a : Atlas (hex s) ps cs)
    (m : c∈cs) (e : c.cost=4) : Cycle4 c := by
  have j : Joins ps ps := fun p n => ⟨p,n,by exact ⟨Int.le_refl _,Int.le_refl _,Int.le_refl _,Int.le_refl _,Int.le_refl _,Int.le_refl _⟩⟩
  have l := g.nontrivial
  have cnt := g.count
  have h := regular u g a j (by omega) m
  have r := a.placed _ m
  have d := measuring a.toDivision g.side (inputGrid (Join20.equalOfPerfect g)).2
  rcases smallGraph r (fun _ => a.angular m) h (by omega) with ⟨x,_⟩|⟨_,v|v⟩
  · omega
  · rcases u.range with rfl|⟨p,z⟩
    · exact (noTree a m h.1 d v).elim
    obtain ⟨x,n,t,b⟩ := pathHub r v
    exact (hubImpossible a m h.1 t n d p z b).elim
  exact v

/-- An excess in the component count produces an actual five-region
coarsening, with the retained interface and its four-cycle identified.
Only the fine drawing is supplied. -/
theorem excess (u : Index k) (g : Dissection s k ps) (a : Drawing s ps cs)
    (v : k<1+5*cs.length) :
    ∃c∈cs,Cycle4 c ∧ ∃qs,Division (hex s) qs ∧ Joins ps qs ∧
      cuts (hex s) qs=c.wall ∧ qs.length=5 := by
  rcases a with z|a
  · exact ((clean u g).1 z).elim
  have bad : ∃c∈cs,c.cost=4 := by
    apply Classical.byContradiction
    intro h
    have f (d : Graph) (m : d∈cs) : 5≤d.cost := by
      have := fourPer u g a m
      have : d.cost≠4 := fun e => h ⟨d,m,e⟩
      omega
    have z : tot cs (fun _ => 5) ≤ tot cs Graph.cost := minTot f
    have y (l : List Graph) : tot l (fun _ => 5)=5*(l.length:Int) := by
      induction l <;> simp <;> omega
    rw [y] at z
    have := regionCount a
    have := g.count
    omega
  obtain ⟨d,m,t⟩ := bad
  have r := a.placed _ m
  have nc : Chordless d := fun _ n i l h =>
    (clean u g).1 ⟨_,r.core _ n,i,beamOf a m l,beamOf a m h⟩
  obtain ⟨_,_,qs,b,j,cutsEq,n⟩ := perComponent a m nc
  have := costEq d
  exact ⟨d,m,costFour u g a m t,qs,b,j,cutsEq,by omega⟩

#print axioms cycleOnly
#print axioms costFour
#print axioms excess

end Path04
