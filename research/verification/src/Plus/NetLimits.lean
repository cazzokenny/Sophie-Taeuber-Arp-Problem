import Plus.NetSplit
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

variable {c : Graph} {cs : List Graph}
def NoSmall (p : Box) (ps : List Box) := ∀qs,Division p qs → Joins ps qs →
  2≤qs.length → qs.length≤5 → False
theorem noBinary (g : Division p ps) (h : NoSmall p ps) (u : Binary p (gate ps)) : False := by
  obtain ⟨q,r,a,b,f,l,t⟩ := u
  apply h [q,r] _ _ (by simp) (by simp)
  · refine ⟨g.valid,by simpa using And.intro a b,?_⟩
    intro x;have := t x;simp only [mass,Box.ind];grind
  intro w m
  have k := pinned (g.ok _ m)
  have z : Clear (gate ps) w := fun _ _ h => ⟨_,m,h⟩
  rcases (t _).1.mp (below (g.sub m) k) with i|i
  · exact ⟨q,by simp,contain g.localGate (g.ok _ m) z f k i⟩
  exact ⟨r,by simp,contain g.localGate (g.ok _ m) z l k i⟩

theorem noSmallChord (g : Division p ps) (h : NoSmall p ps)
    (u : Deep p x) (l : Beam (gate ps) x i) (r : Beam (gate ps) x (rev i)) : False :=
  noBinary g h (chordSplit _ g.valid g.localGate (fun _ _ => g.cap) u l r)
theorem fivePer (a : Atlas p ps cs) (h : NoSmall p ps) (m : c∈cs) : 5≤c.cost := by
  have g := a.placed _ m
  have nc : Chordless c := fun _ n _ l r =>
    noSmallChord a.toDivision h (g.core _ n) (beamOf a m l) (beamOf a m r)
  obtain ⟨j,k,qs,t,o,_,q⟩ := perComponent a m nc
  have w := costEq c;have l := permNonempty g
  by_cases u : c.cost<5
  · exact (h _ t o (by omega) (by omega)).elim
  omega

theorem limitFive (d : Division (hex s) ps) (a : Drawing s ps cs) (h : NoSmall (hex s) ps) :
    1+5*cs.length≤ps.length ∧ (1<ps.length → 0<cs.length) := by
  rcases a with ⟨_,n,_,u,v⟩|a
  · exact (noSmallChord d h n u v).elim
  have i : tot cs (fun _ => 5) ≤ tot cs Graph.cost := minTot (fun _ => fivePer a h)
  have y (l : List Graph) : tot l (fun _ => 5)=5*(l.length:Int) := by
    induction l <;> simp <;> omega
  rw [y] at i
  have k := regionCount a
  refine ⟨by omega,?_⟩
  intro t
  cases cs with
  | nil => simp at k;omega
  | cons => simp

/-- These reductions deliberately retain the unresolved finite exclusion. -/
theorem tenToThirteen (d : Division (hex s) ps) (a : Drawing s ps cs) (h : NoSmall (hex s) ps) :
    (ps.length=10 → cs.length=1) ∧ (ps.length=11 ∨ ps.length=13 → cs.length≤2) := by
  have := limitFive d a h;constructor <;> intro t <;> omega
theorem seventeen (d : Division (hex s) ps) (a : Drawing s ps cs) (h : NoSmall (hex s) ps)
    (l : ps.length=17) : cs.length≤3 := by
  have := limitFive d a h;omega

end Net45
