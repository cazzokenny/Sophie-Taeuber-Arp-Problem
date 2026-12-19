import Plus.StepQuadMirror
import Plus.RayLower
open Poly HalfNet Junction Few
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

variable {s : Int} {k : Nat}

theorem deepRot (h : Deep P v) : Deep (forkTurn P) (tw v) := by
  simp only [Deep,forkTurn,tw,turn,turns,V.z] at *;omega

theorem Link.rot (h : Link P ps v w d) :
    Link (forkTurn P) (ps.map forkTurn) (tw v) (tw w) (td d) := by
  obtain ⟨a,b,c,f,u,e⟩ := h
  have er : rev (td d)=td (rev d) := by cases d <;> rfl
  refine ⟨deepRot a,deepRot b,?_,turnFan f,by rw [er];exact turnFan u,?_⟩
  · cases d <;> simp only [toward,td,nxt,tw,V.z] at c ⊢ <;> omega
  intro q m;obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  rw [er]
  rcases e p i with l|l
  · exact .inl (turnStop l)
  exact .inr (turnStop l)

theorem centralRot (c : Central P) : Central (forkTurn P) := by
  simp only [Central,forkTurn,turn,turns] at *;omega

/-- A double Y cannot partition a centrally symmetric parent into
four equal and pairwise noncongruent tiles in the three lattice directions. -/
theorem noLink (g : Part s k P ps) (a : 0<s) (k0 : 0<k)
    (h : Central P) (n : ps.length≤4) (r : Link P ps v w d) : False := by
  have rot : Action forkTurn := turnsOK 2
  have one := moved rot g
  have two := moved rot one
  have c := centralRot h
  have c' := centralRot c
  cases d
  · exact east g a k0 h n r
  · exact east one a k0 c (by simpa) r.back.rot
  · exact east two a k0 c' (by simpa) r.rot.rot
  · exact east g a k0 h n r.back
  · exact east one a k0 c (by simpa) r.rot
  · exact east two a k0 c' (by simpa) r.back.rot.rot

theorem forceStar (g : Part s k P ps) (a : 0<s) (k0 : 0<k)
    (h : Central P) (n : ps.length≤4)
    (z : ∀ p∈ps,∀ u : Int,p.area≠u^2) (l : Place P ps v) :
    ∃ u,Deep P u ∧ star (runs ps u) := by
  apply Classical.byContradiction
  intro t
  obtain ⟨_,_,r⟩ := alternative ⟨webOf g,n,z⟩ l (fun u j f => t ⟨u,j,f⟩)
  exact noLink g a k0 h n r
#print axioms noLink
#print axioms forceStar

end Quad05
