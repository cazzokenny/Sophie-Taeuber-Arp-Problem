import Plus.Work69Ring
import Plus.Work69Hub
import Plus.Work69Rank
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

/-- No acyclic cost-four component can occur with integral sector fees. -/
theorem noPath (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c)
    (g : Meter s 9 (gate ps)) : ¬ Path3 c := by
  intro t
  obtain ⟨x,n,r,b⟩ := pathHub (a.placed _ m) t
  exact Path69.hubNine a m h r n g b

theorem connectedAtlas (u : Range k) (g : Dissection s k ps)
    (a : Atlas (hex s) ps cs) : cs.length=1 := by
  rcases count u g a with h|⟨rfl,h,n⟩
  · exact h
  obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil cs (by intro e;rw [e] at h;contradiction)
  have j := inputGrid (Join20.equalOfPerfect g)
  exact (noPath a m (regular u g a m).1 (measuring j.1 g.side j.2)
    (Crown69.onlyTree g a m (n c m))).elim

theorem singleton (u : Range k) (g : Dissection s k ps) :
    ∃c, Atlas (hex s) ps [c] := by
  obtain ⟨cs,a⟩ := Weave.atlas (inputGrid (Join20.equalOfPerfect g)).1 (clean u g).1
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (connectedAtlas u g a)
  exact ⟨c,a⟩

def Joined (s : Int) (ps : List Box) :=
  Weave.Count s ps 1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
    active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w

theorem joined (u : Range k) (g : Dissection s k ps) : Joined s ps := by
  obtain ⟨c,a⟩ := singleton u g
  exact ⟨Weave.countOfAtlas a,fun _ _ => Weave.singleWalk a rfl⟩

theorem sevenConnected (g : Dissection s 7 ps) : Joined s ps :=
  joined (by unfold Range;decide) g

theorem eightConnected (g : Dissection s 8 ps) : Joined s ps :=
  joined (by unfold Range;decide) g

theorem nineConnected (g : Dissection s 9 ps) : Joined s ps :=
  joined (by unfold Range;decide) g

/-- The graph parameters are obtained from a fine perfect dissection.
The side is an arbitrary positive integer. -/
theorem network (u : Range k) (g : Dissection s k ps) :
    ∃c,Atlas (hex s) ps [c] ∧ Regular c ∧
      4≤c.r ∧ c.r≤k ∧ c.g=(k:Int)-c.r ∧
      (c.nodes.length:Int)≤2*k-c.r-2 ∧ c.e=c.nodes.length+(k:Int)-c.r-1 := by
  obtain ⟨c,a⟩ := singleton u g
  have m : c∈[c] := List.mem_cons_self
  have r := regular u g a m
  have v := a.placed _ m
  have e := regionCount a
  simp only [consTot,nilTot,costEq] at e
  have d := Rim69.nonnegative v
  have p := degreeBound v
  have t := g.count
  refine ⟨c,a,r,Rim69.fourSpokes u.1 g a,by omega,by omega,by omega,?_⟩
  unfold Graph.g at *;omega

#print axioms joined
#print axioms network

end Floor69
