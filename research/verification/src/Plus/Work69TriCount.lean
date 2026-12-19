import Plus.Work69Cycle
import Plus.Work69Diagonal
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

noncomputable def newEdges (ps : List Box) (c : Graph) :=
  tot c.nodes (fun v => valence ps v-3)
noncomputable def triangles (ps : List Box) (c : Graph) :=
  tot c.nodes (fun v => valence ps v-2)

/-- Numerical obligations for a subsequent triangulation. The two sums
are the number of diagonals and triangles prescribed by polygon sizes. -/
theorem budgets (g : Dissection s k ps) (a : Atlas (hex s) ps [c]) :
    0≤newEdges ps c ∧
    (c.edges.length:Int)+newEdges ps c=3*k-c.r-3 ∧
    triangles ps c=2*k-c.r-2 ∧
    tot ps (degree ps)=2*(c.nodes.length+(k:Int)-1) := by
  have h : tot c.nodes (valence ps)=c.e+c.e+c.r := by
    rw [changeTot (fun v m => (sectors a m).1),Net45.handshake (a.placed _ List.mem_cons_self)]
  have x : tot c.nodes (fun _ => 2)=2*(c.nodes.length:Int) := by
    rw [show (2:Int)=1+1 by decide,addTot,oneTot];omega
  have y : tot c.nodes (fun _ => 3)=3*(c.nodes.length:Int) := by
    rw [show (3:Int)=2+1 by decide,addTot,oneTot,x];omega
  have z : tot c.nodes (fun _ => 3)≤tot c.nodes (valence ps) :=
    minTot fun _ m => (sectors a m).2.1
  have r := regionCount a
  simp only [consTot,nilTot,Graph.cost] at r
  have j := g.count
  have l := Net45.partition c
  rw [newEdges,triangles,subTot,subTot,handshake a]
  omega

theorem junctionCaps (g : Dissection s k ps) (a : Atlas (hex s) ps [c]) :
    (c.nodes.length:Int)≤2*k-c.r-2 ∧
    2*k-c.r-2≤4*(c.nodes.length:Int) := by
  have e := (budgets g a).2.2.1
  have l : tot c.nodes (fun _ => 1) ≤ triangles ps c := by
    apply minTot;intro v m;have := (sectors a m).2.1;omega
  have b : triangles ps c ≤ tot c.nodes (fun _ => 1+1+(1+1)) := by
    apply minTot;intro v m;have := (sectors a m).2.2;omega
  rw [oneTot] at l
  rw [addTot,addTot,oneTot] at b
  omega

#print axioms budgets
#print axioms junctionCaps

end Dual69
