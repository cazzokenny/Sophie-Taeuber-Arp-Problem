import Plus.Work69Four
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Rim69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

def exitAt (c : Graph) (v : V) (e : Net45.Edge) :=
  (v=e.a ∨ v=e.b) ∧ v∉c.nodes

theorem witness (a : Atlas (hex s) ps [c]) (h : Tip s ps v) :
    1≤tot c.edges (fun e => tag (exitAt c v e)) := by
  obtain ⟨u,d,t⟩ := h
  obtain ⟨b,i,w⟩ := (a.trace v d).mp t
  have eq := List.mem_singleton.mp i
  subst b
  obtain ⟨e,f,p⟩ := w
  have r := a.placed c i
  refine someTag f ⟨?_,fun m => u (r.core _ m)⟩
  rcases p with (g|g)|g
  · exact .inl g.1
  · exact .inr g.1
  exact (u (r.openSeg _ f _ g.1).1).elim

theorem tipBound {l : List V} (a : Atlas (hex s) ps [c]) (n : l.Nodup)
    (h : ∀v∈l,Tip s ps v) : (l.length:Int)≤c.r := by
  have t : tot l (fun _ => 1)≤tot l (fun v => tot c.edges (fun e => tag (exitAt c v e))) :=
    minTot fun v m => witness a (h v m)
  rw [oneTot,swapTot] at t
  refine Int.le_trans t (minTot ?_)
  intro e m
  have u := (a.placed _ List.mem_cons_self).anchor e m
  rw [once n _ (by unfold exitAt;grind)]
  unfold exitAt Graph.inner tag
  split <;> split <;> grind

theorem fourSpokes (u : 7≤k) (g : Dissection s k ps) (a : Atlas (hex s) ps [c]) :
    4≤c.r := by
  obtain ⟨x,y,z,w,f,i,j,l,b,d,e,t,p,q⟩ := fourTips u g
  have n : [x,y,z,w].Nodup := by simp [b,d,e,t,p,q]
  exact tipBound a n (by simp only [List.forall_mem_cons,List.not_mem_nil];grind)

#print axioms fourSpokes

end Rim69
