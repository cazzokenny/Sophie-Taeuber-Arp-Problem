import Plus.StepNarrowMesh
import Plus.StepPanResult
import Plus.StepQuintResult
open Poly hiding L R
open HalfNet HalfNet.D Net45 Junction
namespace Narrow04
set_option maxHeartbeats 4000000
variable {p q : Box} {v w u : V} {d : D} {s a b e : Int} {k : Nat}
variable {ps qs : List Box} {F : Gates} {x y z : V} {i j : D} {c : Graph} {cs : List Graph}

def Index (k : Nat) := k=10 ∨ k=11 ∨ k=13 ∨ k=17
theorem Index.range (u : Index k) : Range k := by
  rcases u with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨p11,by decide⟩
  · exact .inr ⟨p13,by decide⟩
  exact .inr ⟨p17,by decide⟩

theorem clean (u : Index k) (g : Dissection s k ps) :
    (¬HasChord s (gate ps)) ∧ NoFullY s (gate ps) := by
  have h : ¬ContainsY s ps := by
    rcases u with rfl|rfl|rfl|rfl
    · exact Ten04.noTenY g
    · exact Arm05.noElevenY g
    · exact Quad05.noThirteenY g
    exact Quint05.noSeventeenY g
  refine ⟨?_,fun _ m i l r => h ⟨_,m,i,l,r⟩⟩
  rintro ⟨v,l,d,x,y⟩
  rcases u.range with rfl|⟨p,f⟩
  · exact Pan04.noTenChord g (toLine g.valid l x y)
  have m := inputGrid (Join20.equalOfPerfect g)
  exact noChord p f d (measuring m.1 g.side m.2) l x y

def NoFour (p : Box) (ps : List Box) := ∀qs,Division p qs → Joins ps qs →
  2≤qs.length → qs.length≤4 → False

/-- No drawing, embedded graph, or precomputed list of junctions is required. -/
theorem noFour (u : Index k) (g : Dissection s k ps) : NoFour (hex s) ps := by
  intro qs b j l f
  obtain ⟨c,h⟩ := clean u g
  have r : ¬HasChord s (gate qs) := by
    rintro ⟨v,t,d,x,y⟩
    exact c ⟨v,t,d,fun _ m e => x _ m (joinsGate j e),fun _ m e => y _ m (joinsGate j e)⟩
  have m := measuring b g.side (joinsPaid (Join20.equalOfPerfect g) b j l)
  exact fourImpossible u.range b m r (inheritsY j h) l f

theorem atLeastFive (u : Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) : 5≤qs.length :=
  by apply Classical.byContradiction;intro z;exact noFour u g qs b j l (by omega)
#print axioms clean
#print axioms noFour
#print axioms atLeastFive

end Narrow04
