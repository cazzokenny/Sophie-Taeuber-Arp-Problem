import Plus.RayEnds
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 1900000
variable {s : Int} {k : Nat} {ps : List Box} {v w : V} {d : D} {p : Box}

def tw (v : V) : V := ⟨-v.z,v.x⟩
def td (d : D) := nxt (nxt d)
def forkTurn (p : Box) := turns p 2
theorem turnDeep (h : deep s true v) : deep s true (tw v) := by
  simp only [deep,tw,V.z] at *;omega
theorem turnStop (h : stopAt v d p) : stopAt (tw v) (td d) (forkTurn p) := by
  cases d <;> simp only [td,nxt,stopAt,tw,forkTurn,turn,turns,V.z] at * <;> omega
theorem turnFan (h : fan (runs ps v) d) : fan (runs (ps.map forkTurn) (tw v)) (td d) := by
  have run {e : D} (f : runs ps v e) : runs (ps.map forkTurn) (tw v) (td e) := by
    intro q m
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    exact turnStop (f _ i)
  cases d <;> simp [td,nxt,fan] at h ⊢ <;> exact ⟨run h.1,run h.2⟩
theorem turnCross (g : Cross s true ps v w d) :
    Cross s true (ps.map forkTurn) (tw v) (tw w) (td d) := by
  obtain ⟨a,b,c,f,u,e⟩ := g
  have er : rev (td d)=td (rev d) := by cases d <;> rfl
  refine ⟨turnDeep a,turnDeep b,?_,turnFan f,by rw [er];exact turnFan u,?_⟩
  · cases d <;> simp only [toward,td,nxt,tw,V.z] at c ⊢ <;> omega
  intro q m;obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  rw [er]
  rcases e p i with l|l
  · exact .inl (turnStop l)
  exact .inr (turnStop l)

theorem turnPart (h : Dissection s k ps) : Dissection s k (ps.map forkTurn) := by
  have a : Action forkTurn := turnsOK 2
  have g := moved a (whole h)
  rw [show forkTurn (hex s)=hex s by simp [forkTurn,hex,turns,turn]] at g
  refine ⟨h.side,h.nontrivial,by simp [h.count],g.ok,g.cover,?_,g.unique⟩
  intro p m;rw [count_area _ (g.ok p m)]
  have := g.areas p m;unfold weight at this;grind

theorem noEastFork (g : Dissection s 4 ps) (e : Cross s true ps v w E) : False :=
  impossibleEast (whole g) (hexMesh g (by decide)) e

theorem noFour : ¬Attainable 4 := by
  rintro ⟨s,ps,g⟩
  obtain ⟨_,v,w,d,e⟩ := forceCross g (by decide) (by decide)
  cases d
  · exact noEastFork g e
  · exact noEastFork (turnPart g) (turnCross (HalfNet.flip e))
  · exact noEastFork (turnPart (turnPart g)) (turnCross (turnCross e))
  · exact noEastFork g (HalfNet.flip e)
  · exact noEastFork (turnPart g) (turnCross e)
  · exact noEastFork (turnPart (turnPart g)) (turnCross (turnCross (HalfNet.flip e)))

/-- The first part of the lower bound in Study 01, at every integer scale. -/
theorem lowerFive (h : Attainable k) : 5≤k := by
  have l : 2≤k := by obtain ⟨_,_,u⟩ := h;exact u.nontrivial
  by_cases a : k=2
  · subst k;exact False.elim (noTwo h)
  by_cases b : k=3
  · subst k;exact False.elim (noThree h)
  by_cases c : k=4
  · subst k;exact False.elim (noFour h)
  omega
#print axioms noFour
#print axioms lowerFive
end HalfNet
