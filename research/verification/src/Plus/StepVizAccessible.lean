import Plus.StepVizShift
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Exact
/-- In U, X=1-y and Y=z-c in the local nonswapped convention.
    These variables are increments of readings on the fixed-scale diagram.
    Cut endpoints on through-lines impose no equation. The only three-way
    relation is dz=dx+dy. A removed side has its own strip reading. -/
structure Exterior where
  dx : Rat
  dy : Rat
  dz : Rat
  cutX : Rat
  cutY : Rat

def Allowed (k : Nat) (e : Exterior) (u : Support → Rat) :=
  e.dz=e.dx+e.dy ∧
  if k%2=0 then
    u (.inl 0)=(if k=0 then 0 else e.cutX) ∧ u (.inl 13)= -e.dy ∧
    u (.inr 0)=(if k=0 then e.dz else e.cutY) ∧ u (.inr 12)=0
  else
    u (.inl 0)=e.cutY ∧ u (.inl 13)=0 ∧
    u (.inr 0)=(if k=1 then 0 else e.cutX) ∧ u (.inr 12)= -e.dy

def still : Exterior := ⟨0,0,0,0,0⟩

theorem extendFixed (k : Nat) (x : Board Rat) (b : Killed (D Rat) x) (p : Fixed x) :
    ∃ u, Allowed k still u ∧ spans u=x := by
  obtain ⟨u,rfl⟩ := realize x b
  obtain ⟨i,j,v,t⟩ := fixedEdges p
  exact ⟨anchor u,by simp only [Allowed,still,i,j,v,t];split <;> simp <;> grind,noMove _ _ _⟩

theorem extendAll (k : Nat) (u : Support → Rat) :
    ∃ e v, Allowed k e v ∧ spans v=spans u := by
  by_cases p : k%2=0
  · let v := anchor u
    let a := v (.inl 13)
    let b := v (.inr 0)
    have c : v (.inl 0)=0 ∧ v (.inr 12)=0 := by simp only [v,anchor,translate];grind
    refine ⟨⟨b+a,-a,b,0,b⟩,v,?_,noMove _ _ _⟩
    simp only [Allowed,p,if_true,c.1,c.2,a,b];split <;> grind
  let v := translate u (-u (.inl 13)) (-u (.inr 0))
  let a := v (.inr 12)
  have c : v (.inl 13)=0 ∧ v (.inr 0)=0 := by simp only [v,translate];grind
  refine ⟨⟨a,-a,0,0,v (.inl 0)⟩,v,?_,noMove _ _ _⟩
  simp only [Allowed,p,if_false,c.1,c.2,a];split <;> grind

theorem fullResponse (k : Nat) (m : Mark) (s : Support) :
    ∃ e v,Allowed k e v ∧ ∀ i,response m (spans v) i=boundary m i s := by
  obtain ⟨e,v,h,w⟩ := extendAll k (basis s)
  exact ⟨e,v,h,fun i => by rw [w,evaluated]⟩

theorem receiverInArm (k : Nat) {v : Board Rat} (p : Interior v) (g : Killed (D Rat) v)
    (a : Face → Rat) (h : Load a) :
    ∃ u,Allowed k still u ∧ Fixed (spans u) ∧ ∀ i,variation v i (spans u)=a i := by
  obtain ⟨x,t,b,r⟩ := derivatives p g a h
  obtain ⟨u,w,rfl⟩ := extendFixed k x b t
  exact ⟨u,w,t,r⟩
#print axioms fullResponse
#print axioms receiverInArm
end Frame09
