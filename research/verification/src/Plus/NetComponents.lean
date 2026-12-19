import Plus.NetExtreme
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {s : Edge} {cs : List Graph} {ps : List Box}
noncomputable def facing (c : Graph) (s : Edge) : D :=
  if s.a∈c.nodes then s.dir else rev s.dir
def pointsOut (c : Graph) (s : Edge) (d : D) :=
  ¬c.inner s ∧ (facing c s=d ∨ facing c s=nxt d)

theorem witnessed (h : Escapes c d) : 1≤tot c.edges (fun s => tag (pointsOut c s d)) := by
  obtain ⟨v,m,i,k,w,⟨s,n,u⟩,f⟩ := h
  apply someTag n
  unfold pointsOut Graph.inner facing
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind

theorem twice (c : Graph) (s : Edge) :
    tot dirs (fun d => tag (pointsOut c s d))=tag (¬c.inner s)+tag (¬c.inner s) := by
  by_cases u : c.inner s
  · simp [u,pointsOut,tag,zeroTot]
  simp only [pointsOut,u,not_false_eq_true,true_and]
  cases facing c s <;> simp [dirs,nxt,tag]

theorem threeSpokes (g : Placed p c) (a : ∀v∈c.nodes,star (c.wall v)) (b : Chordless c) :
    3≤c.r := by
  have t : tot dirs (fun _ => 1) ≤ tot dirs (fun d => tot c.edges (fun s => tag (pointsOut c s d))) :=
    minTot (fun d _ => witnessed (escape g a b d))
  rw [oneTot,swapTot,changeTot (fun s _ => twice c s),addTot] at t
  change (6:Int)≤c.r+c.r at t
  omega

def Counts (p : Box) (ps : List Box) (c : Graph) : Prop :=
  3≤c.r ∧ (c.nodes.length:Int)≤c.r+2*c.g-2 ∧
    ∃qs,Division p qs ∧ Joins ps qs ∧ cuts p qs=c.wall ∧ (qs.length:Int)=c.r+c.g
theorem perComponent (a : Atlas p ps cs) (m : c∈cs) (b : Chordless c) :
    Counts p ps c := by
  have g := a.placed _ m
  obtain ⟨qs,k,j,w⟩ := a.retain m
  exact ⟨threeSpokes g (fun _ => a.angular m) b,degreeBound g,qs,k,j,w,by
    rw [componentCount k g w,costEq];omega⟩

/-- Studies 04.06 and 05.15. Vertices and compressed segments are input,
    and the coarser polygons are constructed from the original tiling. -/
theorem components (a : Atlas p ps cs) (h : ∀c∈cs,Chordless c) :
    (∀c∈cs,Counts p ps c) ∧
    tot cs (fun c => c.r+c.g-1)=(ps.length:Int)-1 := by
  refine ⟨fun c m => perComponent a m (h c m),?_⟩
  rw [regionCount a,changeTot (fun c _ => (costEq c).symm)];omega

end Net45
