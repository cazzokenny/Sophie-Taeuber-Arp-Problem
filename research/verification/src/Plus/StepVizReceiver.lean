import Plus.StepVizPins
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

def Load (a : Face → Rat) := a 0=0 ∧ total faces a=0

theorem derivatives {v : Board Rat} (p : Interior v) (u : Killed (D Rat) v)
    (a : Face → Rat) (h : Load a) :
    ∃ x : Board Rat, Fixed x ∧ Killed (D Rat) x ∧ ∀ i,variation v i x=a i := by
  let E : List (Eqn Slot Rat) := (readings.map fun f => (f,(0:Rat))) ++
    (interior.map fun i => (variation v i,a i))
  have l : E.length≤slots.length := by
    simp only [E,List.length_append,List.length_map,nRead,nInterior,slotCount];decide
  have g : ∀ z∈E,Linear z.1 := by
    intro z t;rcases List.mem_append.mp t with w|w <;>
      obtain ⟨j,k,rfl⟩ := List.mem_map.mp w
    · exact linearRead j k
    exact variationLinear _ _
  have m (i : Face) (r : i≠0) (s : i≠1) : (variation v i,a i)∈E :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,by simp [interior,r,s,allFaces],rfl⟩))
  have k (x) (t : ∀ z∈E,z.1 x=0) : ∀ i,x i=0 := by
    obtain ⟨r,b⟩ := pinned (x:=x) (fun f c =>
      t (f,0) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f,c,rfl⟩))))
    exact injective p u b r (fun i w e => t _ (m i w e))
  obtain ⟨x,t⟩ := solve slots E slotOnce allSlots l g k
  obtain ⟨r,b⟩ := pinned (x:=x) (fun f c =>
    t (f,0) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f,c,rfl⟩))))
  have e (i : Face) (s : i≠1) : variation v i x=a i := by
    by_cases j : i=0
    · rw [j,h.1];unfold variation;rw [r.1,r.2];grind
    exact t _ (m i j s)
  refine ⟨x,r,b,fun i => ?_⟩
  by_cases w : i=1
  · have y := totalVariation u b
    have z : total faces (fun j => variation v j x+(-1)*a j)=0 := by
      rw [addSum,mulSum,y,h.2];grind
    have q := oneLeft (i:=1) z (by intro j c;rw [e j c];grind)
    rw [w];grind
  exact e i w

def Receives (v : Board Rat) (m : Mark) :=
  m 0=false ∧ Several m ∧ Two (boundary m) ∧
    ∀ a : Face → Rat, total faces a=0 → (∀ i,m i=false → a i=0) →
      ∃ y : Support → Rat,(∀ i,m i=false → ∀ b,spans y (i,b)=0) ∧
        ∀ i,variation v i (spans y)=a i

theorem minimal {v : Board Rat} (p : Interior v) (u : Killed (D Rat) v) :
    Receives v activeAll ∧ ∀ m,Receives v m → m=activeAll := by
  constructor
  · refine ⟨rfl,⟨1,2,by decide,rfl,rfl⟩,fullRank,?_⟩
    intro a t s
    obtain ⟨x,k,b,e⟩ := derivatives p u a ⟨s 0 rfl,t⟩
    obtain ⟨y,rfl⟩ := realize x b
    refine ⟨y,?_,e⟩
    intro i h c
    have w : i=0 := by simpa [activeAll] using h
    rw [w];cases c;exact k.1;exact k.2
  rintro m ⟨g,a,b,_⟩
  funext i
  by_cases q : i=0
  · rw [q,g];rfl
  have z : m i=true := by
    cases h : m i
    · exact False.elim (minimalRank g a ⟨i,q,h⟩ b)
    rfl
  simp [activeAll,z,q]
#print axioms minimal
end Frame09
