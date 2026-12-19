import Plus.StepNarrowFive
open Poly hiding L R
open HalfNet HalfNet.D Net45 Junction
namespace Narrow04
set_option maxHeartbeats 4000000
variable {p q : Box} {v w u : V} {d : D} {s a b e : Int} {k : Nat}
variable {ps qs : List Box} {F : Gates} {x y z : V} {i j : D} {c : Graph} {cs : List Graph}

theorem fourPer (u : Index k) (g : Dissection s k ps)
    (a : Atlas (hex s) ps cs) (m : c∈cs) : 4≤c.cost := by
  have b := a.placed _ m
  have nc : Chordless c := fun _ n i l r =>
    (clean u g).1 ⟨_,b.core _ n,i,beamOf a m l,beamOf a m r⟩
  obtain ⟨j,k1,qs,t,o,_,q⟩ := perComponent a m nc
  have w := costEq c;have l := permNonempty b
  have := atLeastFive u g t o (by omega)
  omega

theorem allAtLeast {l : List Graph} (f : ∀c∈l,4≤c.cost) :
    4*(l.length:Int)≤tot l Graph.cost := by
  have a : tot l (fun _ => 4) ≤ tot l Graph.cost := minTot (fun _ => f _)
  have b (z : List Graph) : tot z (fun _ => 4)=4*(z.length:Int) := by
    induction z <;> simp <;> omega
  rw [b] at a;exact a

theorem exactBudget {l : List Graph} (f : ∀c∈l,4≤c.cost)
    (b : tot l Graph.cost=4*(l.length:Int)) (m : c∈l) : c.cost=4 := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    have g : ∀d∈l,4≤d.cost := fun _ n => f _ (List.mem_cons_of_mem _ n)
    have y := f x List.mem_cons_self
    have := allAtLeast g
    simp only [consTot,List.length_cons,Int.natCast_add,Int.natCast_one] at b
    rcases List.mem_cons.mp m with rfl|t
    · omega
    exact ih g (by omega) t

theorem components (u : Index k) (g : Dissection s k ps) (a : Drawing s ps cs) :
    1+4*cs.length≤k ∧ 0<cs.length := by
  rcases a with e|a
  · exact ((clean u g).1 e).elim
  have h := allAtLeast (l:=cs) (fun _ v => fourPer u g a v)
  have t := regionCount a
  have n := g.count
  refine ⟨by omega,?_⟩
  cases cs with
  | nil => have := g.nontrivial;simp at t;omega
  | cons => simp

theorem elevenBound (g : Dissection s 11 ps) (a : Drawing s ps cs) : cs.length≤2 := by
  have := components (.inr (.inl rfl)) g a;omega

theorem onlyRings (u : k=13 ∨ k=17) (g : Dissection s k ps) (a : Drawing s ps cs)
    (t : k=1+4*cs.length) : ∀c∈cs,Cycle4 c := by
  have r : Index k := .inr (.inr u)
  rcases a with e|a
  · exact ((clean r g).1 e).elim
  have e := regionCount a
  have n := g.count
  have l : 2≤ps.length := by omega
  have p : k=13 ∨ k=17 := u
  have hp : IsPrime k := by rcases p with rfl|rfl;exact p13;exact p17
  have big : 11≤k := by omega
  have m := inputGrid (Join20.equalOfPerfect g)
  have d := measuring m.1 g.side m.2
  intro c i
  have cost := exactBudget (l:=cs) (fun _ v => fourPer r g a v) (by omega) i
  have b := a.placed _ i
  have h := primeRegular a d hp big (clean r g).2 i
  have q := smallGraph b (fun _ => a.angular i) h (by omega)
  rcases q with ⟨j,_⟩|⟨_,j|j⟩
  · omega
  · obtain ⟨x,v,w,y⟩ := pathHub b j
    exact (hubImpossible a i h.1 w v d hp big y).elim
  exact j

#print axioms components
#print axioms elevenBound
#print axioms onlyRings

end Narrow04
