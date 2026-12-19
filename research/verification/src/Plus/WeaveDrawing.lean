import Plus.WeaveComponent
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

theorem findRoot (g : Division (hex s) ps) (z : ¬HasChord s (gate ps))
    (a : cuts (hex s) ps x d) : ∃v,Node s ps v ∧ (graph s ps v).wall x d := by
  obtain ⟨e,h,t⟩ := coverRay g a
  rcases anchored g z h with m|m
  · exact ⟨e.a,m,e,(graphEdges g).mpr ⟨h,.inl ⟨m,same _⟩⟩,t⟩
  exact ⟨e.b,m,e,(graphEdges g).mpr ⟨h,.inr ⟨m,same _⟩⟩,t⟩

theorem listOfGraphs (s : Int) (ps : List Box) :
    ∃cs : List Graph,cs.Nodup ∧ ∀c,c∈cs ↔ ∃v,Node s ps v ∧ c=graph s ps v := by
  let ns := collect (sites s) (Node s ps)
  obtain ⟨cs,n,f,l⟩ := finiteMap (as:=ns) (r:=fun v c => c=graph s ps v)
    (fun v _ => ⟨graph s ps v,rfl⟩)
  refine ⟨cs,n,fun c => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨v,m,rfl⟩ := l _ h
    exact ⟨v,(collected (fun _ t => nodeMem t) v).mp m,rfl⟩
  rintro ⟨v,t,rfl⟩
  obtain ⟨c,m,rfl⟩ := f _ ((collected (fun _ t => nodeMem t) v).mpr t)
  exact m

/-- Each maximal segment is present once. At external endpoints only
the ray determines the component. At internal sites any incident ray works. -/
theorem atlas (g : Division (hex s) ps) (z : ¬HasChord s (gate ps)) :
    ∃cs,Atlas (hex s) ps cs := by
  obtain ⟨cs,n,f⟩ := listOfGraphs s ps
  refine ⟨cs,g,n,?_,?_,?_,?_⟩
  · intro c m
    obtain ⟨v,t,rfl⟩ := (f _).mp m;exact place g t
  · intro x d
    constructor
    · intro h
      obtain ⟨v,t,y⟩ := findRoot g z h
      exact ⟨_,(f _).mpr ⟨v,t,rfl⟩,y⟩
    rintro ⟨c,m,k⟩
    obtain ⟨v,t,rfl⟩ := (f _).mp m
    exact actual g k
  · intro c m b j x d l r
    obtain ⟨v,_,rfl⟩ := (f _).mp m
    obtain ⟨w,_,rfl⟩ := (f _).mp j
    exact (commonRay g l r).graphEq
  intro c m b j x u d i l r
  obtain ⟨v,_,rfl⟩ := (f _).mp m
  obtain ⟨w,_,rfl⟩ := (f _).mp j
  exact (commonSite g u l r).graphEq

/-- Drawing itself also permits the case of a complete chord. -/
theorem drawing (g : Division (hex s) ps) : ∃cs,Drawing s ps cs := by
  by_cases h : HasChord s (gate ps)
  · exact ⟨[],.inl h⟩
  obtain ⟨cs,t⟩ := atlas g h
  exact ⟨cs,.inr t⟩

open Narrow04 in
theorem noCoarseChord (u : Index k) (g : Dissection s k ps)
    (j : Joins ps qs) : ¬HasChord s (gate qs) := by
  rintro ⟨v,t,d,l,r⟩
  exact (clean u g).1 ⟨_,t,d,fun _ m e => l _ m (joinsGate j e),
    fun _ m e => r _ m (joinsGate j e)⟩

theorem perfect (u : Narrow04.Index k) (g : Dissection s k ps) :
    ∃cs,Atlas (hex s) ps cs :=
  atlas (inputGrid (Join20.equalOfPerfect g)).1 (Narrow04.clean u g).1

/-- No drawing data occurs among the hypotheses. -/
theorem unframed (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (f : qs.length≤5) :
    qs.length=5 ∧ ∃c,Atlas (hex s) qs [c] ∧ Cycle4 c := by
  obtain ⟨cs,a⟩ := atlas b (noCoarseChord u g j)
  obtain ⟨z,c,rfl,t⟩ := Path04.cycleOnly u g b j (.inr a) l f
  exact ⟨z,c,a,t⟩

#print axioms atlas
#print axioms drawing
#print axioms unframed

end Weave
