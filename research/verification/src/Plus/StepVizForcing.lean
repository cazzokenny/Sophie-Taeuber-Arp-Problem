import Plus.StepVizLift
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Sel05
variable {K : Type} [Field K] [Domain K]

def elementary (i j : Face) : Rat :=
  if i=0 then 0 else (if j=i then 1 else 0)-(if j=1 then 1 else 0)

theorem loadElementary (i : Face) : Load (elementary i) := by
  have n : (0:Face)≠1 := by decide
  by_cases e : i=0
  · refine ⟨by simp [elementary,e],sumZero _ (by simp [elementary,e])⟩
  refine ⟨by simp [elementary,e,n,Ne.symm e];grind,?_⟩
  calc
    _ = total faces (fun j => (if j=i then (1:Rat) else 0)+(-1)*(if j=1 then 1 else 0)) := by
      apply sumEq;intro j _;unfold elementary;rw [if_neg e];grind
    _ = 0 := by
      rw [addSum,mulSum,oneSum faceOnce (allFaces i) (fun _ => (1:Rat)),
        oneSum faceOnce (allFaces 1) (fun _ => (1:Rat))];grind

theorem rebuild (a : Face → K) (e : a 0=0) (g : total faces a=0) (i : Face) :
    summed a (fun j => elementary j i)=a i := by
  let m : K := if i=1 then -1 else 0
  calc
    _ = total faces (fun j => (if j=i then a j else 0)+m*a j) := by
      apply sumEq;intro j _
      by_cases u : j=0
      · subst j;simp [elementary,e];grind
      dsimp only [elementary,m];rw [if_neg u,Hom.sub]
      by_cases k : j=i
      · subst j;rw [if_pos rfl,if_pos rfl];split <;> simp only [Hom.one,Hom.zero] <;> grind
      rw [if_neg k,if_neg (Ne.symm k)];split <;> simp only [Hom.one,Hom.zero] <;> grind
    _ = _ := by rw [addSum,mulSum,oneSum faceOnce (allFaces i),g];grind

def zeros {T : Type} [Zero T] (u : Support → T) :=
  u (.inl 0)=0 ∧ u (.inl 13)=0 ∧ u (.inr 0)=0 ∧ u (.inr 12)=0

theorem directions {v : Board Rat} (p : Interior v) (g : Killed (D Rat) v) (j : Face) :
    ∃ u, zeros u ∧ ∀ i,variation v i (spans u)=elementary j i := by
  obtain ⟨x,t,b,r⟩ := derivatives p g _ (loadElementary j)
  obtain ⟨u,rfl⟩ := realize _ b
  exact ⟨anchor u,fixedEdges t,by unfold anchor;rw [noMove];exact r⟩

noncomputable def rate (v : Board Rat) (u : Support → K) (i : Face) :=
  (Scalars.emb K).f (v (i,false))*spanK u (i,true)+
    (Scalars.emb K).f (v (i,true))*spanK u (i,false)

theorem force (K : Type) [Field K] [Domain K] {v : Board Rat}
    (p : Interior v) (g : Killed (D Rat) v) (a : Face → K) (e : a 0=0) (h : total faces a=0) :
    ∃ u : Support → K,zeros u ∧ ∀ i,rate v u i=a i := by
  let r := fun j => Classical.choose (directions p g j)
  have b (j : Face) : zeros (r j) ∧ ∀ i,variation v i (spans (r j))=elementary j i :=
    Classical.choose_spec (directions p g j)
  refine ⟨fun t => summed a (fun j => r j t),?_,fun i => ?_⟩
  · exact ⟨summedZero a (fun j => (b j).1.1),summedZero a (fun j => (b j).1.2.1),
      summedZero a (fun j => (b j).1.2.2.1),summedZero a (fun j => (b j).1.2.2.2)⟩
  unfold rate;rw [spanSum,spanSum]
  refine Eq.trans ?_ (rebuild a e h i)
  unfold summed;rw [←mulSum,←mulSum,←addSum]
  apply sumEq;intro j _;dsimp only;rw [←(b j).2 i];unfold variation;rw [Hom.add,Hom.mul,Hom.mul];grind

#print axioms force
end Frame09
