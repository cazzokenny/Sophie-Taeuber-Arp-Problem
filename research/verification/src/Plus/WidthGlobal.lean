import Plus.WidthLower
import Plus.MapRigidity
open Mixed Poly.Spectrum
namespace Drift
open Dir
set_option maxHeartbeats 1300000

structure Star where
  centre : Six Rat
  other : Dir → Six Rat
structure Flow where
  side : Rat
  source : Rat
  target : Rat

def Star.Valid (A : Rat) (s : Star) := Complete s.centre s.other ∧ area s.centre=2*A
def Star.edge (s : Star) (i : Dir) : Flow :=
  ⟨get (C s.centre) i,sum s.centre,sum (s.other i)⟩
def Star.edges (s : Star) := [a,b,c,d,e,f].map s.edge
def Flow.pair (x : Flow) := [x,Flow.mk x.side x.target x.source]
def Flow.work (x : Flow) := x.side*(x.target-x.source)
def energy (s : Star) := (H s.centre)^2

variable {A : Rat} {U : List Star} {inside outside : List Flow}

theorem starSum (h : ∀ s∈U, Star.Valid A s) :
    2*total energy U ≤ total Flow.work (U.flatMap Star.edges) := by
  induction U with
  | nil => simp only [List.flatMap_nil,total];grind
  | cons i U ih =>
    simp only [List.forall_mem_cons] at h
    have y := ih h.2
    have w := lower h.1.1
    rw [total,List.flatMap_cons,append]
    have f : total Flow.work i.edges =
        weighted i.centre (fun r => sum (i.other r)-sum i.centre) := by
      simp only [Star.edges,List.map_cons,List.map_nil,total,Flow.work,Star.edge,get,weighted,dot];grind
    rw [f];unfold energy at *;grind

theorem outward (h : ∀ s∈U, Star.Valid A s) {x : Flow} (u : x∈U.flatMap Star.edges) :
    x.work≤3*A := by
  obtain ⟨s,i,j⟩ := List.mem_flatMap.mp u
  obtain ⟨dir,_,rfl⟩ := List.mem_map.mp j
  obtain ⟨k,e⟩ := h s i
  have y := oneEdge k dir
  rw [e] at y
  simp only [Flow.work,Star.edge];grind

theorem flux (h : ∀ s∈U, Star.Valid A s)
    (p : (U.flatMap Star.edges).Perm (inside.flatMap Flow.pair ++ outside)) :
    2*total energy U ≤ total Flow.work outside ∧
    total Flow.work outside ≤ 3*A*outside.length := by
  have g : total Flow.work (inside.flatMap Flow.pair)=0 := by
    clear p
    induction inside with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,append,ih]
      simp only [Flow.pair,Flow.work,total];grind
  have f := starSum h
  rw [reorder Flow.work p,append,g] at f
  refine ⟨by grind,?_⟩
  have w : ∀ x∈outside, Flow.work x≤3*A := by
    intro x l
    exact outward h (p.mem_iff.mpr (List.mem_append_right _ l))
  clear p f
  induction outside with
  | nil => simp [total];decide
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at w
    have q := ih w.2
    rw [total,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat];grind

theorem otherBound {ts : List (Six Rat)} (h : ∀ s∈ts, sides (C s) ∧ area s=2*A) :
    total (fun s => H s^2) ts ≤ 2*A*ts.length := by
  induction ts with
  | nil => simp [total];decide
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have w := ih h.2
    obtain ⟨r,_,_,e⟩ := slots x a h.1.1
    have u := (magnitude r).1
    rw [h.1.2] at e
    have v := (commonCharts x a).2.2.2.2
    have q : H x^2≤2*A := by rw [←v];grind
    rw [total,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat];grind
#print axioms flux
#print axioms otherBound
end Drift
