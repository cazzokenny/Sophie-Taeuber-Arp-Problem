import Plus.WeaveBounds
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

/-- Counts and the per-component coarsenings follow from the unit grid. -/
theorem fromGrid (g : Division (hex s) ps) (h : ¬HasChord s (gate ps)) :
    ∃cs,Atlas (hex s) ps cs ∧ Count s ps cs.length ∧
      (∀c∈cs,Counts (hex s) ps c) ∧
      tot cs (fun c => c.r+c.g-1)=(ps.length:Int)-1 := by
  obtain ⟨cs,a⟩ := atlas g h
  exact ⟨cs,a,countOfAtlas a,Net45.components a (fun c m v n d l r =>
    h ⟨v,(a.placed _ m).core _ n,d,beamOf a m l,beamOf a m r⟩)⟩

/-- The weighted prime case, without an input drawing. -/
theorem primeCycle (p : IsPrime k) (o : 11≤k) (l : 0<s) (d : Division (hex s) ps)
    (w : Paid s k ps) (h : NoFullY s (gate ps)) (b : 2≤ps.length) (f : ps.length≤5) :
    ps.length=5 ∧ Count s ps 1 ∧ ∃c,Atlas (hex s) ps [c] ∧ Cycle4 c := by
  have n : ¬HasChord s (gate ps) := by
    rintro ⟨v,u,i,x,y⟩
    exact noChord p o i (measuring d l w) u x y
  obtain ⟨cs,a⟩ := atlas d n
  obtain ⟨e,c,rfl,t⟩ := onlyCycle p o l d (.inr a) w h b f
  exact ⟨e,countOfAtlas a,c,a,t⟩
#print axioms fromGrid
#print axioms primeCycle

end Weave
