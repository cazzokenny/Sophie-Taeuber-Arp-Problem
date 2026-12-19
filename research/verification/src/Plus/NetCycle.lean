import Plus.NetBranches
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

variable {c : Graph} {cs : List Graph}

theorem doubleHub (g : Placed q c) (h : DoubleY c) :
    ∃x∈c.nodes,Hub c x ∧ TwoExits c x := by
  obtain ⟨a,b,t,_⟩ := h
  have u (x : V) (m : x∈c.nodes) : x=a ∨ x=b := by simpa using t.mem_iff.mp m
  refine ⟨a,t.mem_iff.mpr (by simp),?_,b,b,?_⟩
  · intro x m i y n j
    have := u x m;have := u y n;have := noSelf g a;have := noSelf g b;grind
  intro v m f;have := u v m;have := noSelf g a;grind

theorem pathHub (g : Placed q c) (h : Path3 c) :
    ∃x∈c.nodes,Hub c x ∧ TwoExits c x := by
  obtain ⟨a,b,d,t,_,_,k,_⟩ := h
  have u (x : V) (m : x∈c.nodes) : x=a ∨ x=b ∨ x=d := by simpa using t.mem_iff.mp m
  refine ⟨a,t.mem_iff.mpr (by simp),?_,b,d,?_⟩
  · intro x m i y n j
    have := u x m;have := u y n;have := noSelf g a;have := noSelf g b;have := noSelf g d
    have v := Graph.mirror j;grind
  intro v m f;have := u v m;have := noSelf g a;grind

def NoFullY (s : Int) (F : Gates) :=
  ∀x,Deep (hex s) x → ∀i,Beam F x i → Arms F x i → False
def HasChord (s : Int) (F : Gates) :=
  ∃x,Deep (hex s) x ∧ ∃i,Beam F x i ∧ Beam F x (rev i)

theorem primeRegular (a : Atlas (hex s) ps cs) (g : Meter s k (gate ps))
    (p : IsPrime k) (o : 11≤k) (h : NoFullY s (gate ps)) (m : c∈cs) :
    Regular c := by
  have t := a.placed _ m
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v j i l r
    exact noChord p o i g (t.core _ j) (beamOf a m l) (beamOf a m r)
  · intro v j i l r y
    exact h v (t.core _ j) i (beamOf a m l) ⟨beamOf a m r,beamOf a m y⟩
  intro x n y w z d i j u l r v e _ b
  exact noDelta p o i g (t.core _ n) (t.core _ w) (t.core _ d)
    (sideWall a m l) (sideWall a m r) (sideWall a m v) e b

/-- The supplied representation admits a separate direct chord case,
    including a cut with no interior vertex. -/
def Drawing (s : Int) (ps : List Box) (cs : List Graph) :=
  HasChord s (gate ps) ∨ Atlas (hex s) ps cs

/-- Study 05.17. Weights are required only on the input polygons. -/
theorem onlyCycle (p : IsPrime k) (o : 11≤k) (l : 0<s) (d : Division (hex s) ps)
    (a : Drawing s ps cs) (w : Paid s k ps) (h : NoFullY s (gate ps))
    (b : 2≤ps.length) (f : ps.length≤5) :
    ps.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c := by
  have g := measuring d l w
  rcases a with ⟨_,n,i,u,v⟩|a
  · exact (noChord p o i g n u v).elim
  have j : ∀c∈cs,Regular c := fun _ => primeRegular a g p o h
  obtain ⟨c,e,t⟩ := sharpened a j b f
  have m : c∈cs := by simp [e]
  have r := a.placed _ m
  have k : (∃x∈c.nodes,Hub c x ∧ TwoExits c x) → False := by
    rintro ⟨x,n,q,y⟩
    exact hubImpossible a m (j _ m).1 q n g p o y
  rcases t with ⟨_,t⟩|⟨u,t|t⟩
  · exact (k (doubleHub r t)).elim
  · exact (k (pathHub r t)).elim
  exact ⟨u,c,e,t⟩

end Net45
