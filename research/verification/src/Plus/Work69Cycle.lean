import Plus.Work69Round
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

/-- Forward reachability using only directed spokes. -/
inductive Reach (s : Int) (ps : List Box) (p : Box) : Box → Prop
  | start : Reach s ps p p
  | more {q h : Box} : Reach s ps p q → q∈ps → h∈ps → Next s q h → Reach s ps p h

structure Cycle (s : Int) (ps : List Box) : Prop where
  links : ∀p∈ps,∀q∈ps,Next s p q → Outer s p ∧ Outer s q ∧ Neighbors p q
  leave : ∀p∈ps,Outer s p → ∃q∈ps, Next s p q
  arrive : ∀p∈ps,Outer s p → ∃q∈ps, Next s q p
  forwards : ∀p∈ps,∀q∈ps,∀h∈ps,Next s p q → Next s p h → q=h
  backwards : ∀p∈ps,∀q∈ps,∀h∈ps,Next s q p → Next s h p → q=h
  connected : ∀p∈ps,∀q∈ps,Outer s p → Outer s q → Reach s ps p q

/-- The boundary is one directed cycle. This includes tiles touching
the exterior only at a vertex between two distinct spokes. -/
theorem cycle (g : Dissection s k ps) (u : Floor69.Joined s ps) : Cycle s ps := by
  have a := (inputGrid (Join20.equalOfPerfect g)).1
  refine ⟨?_,fun _ _ => successor a,fun _ m => predecessor g u m,
    fun _ m _ n _ i => nextUnique a u m n i,
    fun _ m _ n _ i => prevUnique a u m n i,?_⟩
  · intro p m q n f
    obtain ⟨l,r⟩ := Next.outer g m n f
    obtain ⟨t,v,d,_,h⟩ := f
    exact ⟨l,r,t,v,d,h⟩
  intro p m q n x y
  have z : Closed s ps (Reach s ps p) := fun _ i _ j t f => .more f i j t
  exact (rimTogether g (conserve g u z) m n x y).mp .start

noncomputable def innerCount (s : Int) (ps : List Box) := tot ps (fun p => tag (Core s p))

theorem counts (g : Dissection s k ps) (a : Atlas (hex s) ps [c])
    (u : Floor69.Joined s ps) :
    outerCount s ps=c.r ∧ innerCount s ps=c.g := by
  have x := outer a u
  refine ⟨x,?_⟩
  have sum : outerCount s ps+innerCount s ps=ps.length := by
    rw [outerCount,innerCount,←addTot,←oneTot]
    apply changeTot;intro p m
    rw [←outsideIff g m];unfold tag;split <;> grind
  have e := regionCount a
  simp only [consTot,nilTot,costEq] at e
  omega

#print axioms cycle
#print axioms counts

end Dual69
