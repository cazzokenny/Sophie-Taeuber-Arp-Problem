import Poly.Side
import Poly.Candidates

namespace Poly
set_option maxHeartbeats 22000000
set_option maxRecDepth 16384

def SameLayout (u v : List Box) : Prop :=
  ∃ k, k < 12 ∧ (u.map (fun p => oriented p k)).Perm v

def moment (ps : List Box) := (ps.map (fun p => p.radius^2)).sum
theorem invariant (p : Box) (k : Nat) : (oriented p k).radius = p.radius := by
  have r (q : Box) (n : Nat) : (turns q n).radius = q.radius := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [turns, ← ih]
      unfold turn Box.radius
      grind
  unfold oriented
  rw [r]
  split
  · rfl
  · unfold mirror Box.radius; grind
theorem same_moment {u v} (h : SameLayout u v) : moment u = moment v := by
  obtain ⟨k,_,hp⟩ := h
  have aux {a b : List Int} (hg : a.Perm b) : a.sum = b.sum := by
    induction hg with
    | nil => rfl
    | cons x h ih => simp [ih]
    | swap x y l => simp [Int.add_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  have g := aux (hp.map (fun p => p.radius^2))
  simpa [moment,List.map_map, Function.comp_def, invariant] using g
theorem inequivalent : layouts.Pairwise (fun a b => ¬ SameLayout a b) := by
  have g : (layouts.map moment).Nodup := by decide +kernel
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at g
  exact g.imp (fun d h => d (same_moment h))

def sortedBoxes (ps : List Box) := order (fun p q => p.radius ≤ q.radius) 8 ps
def matchesTable (c : Candidate) : Bool :=
  [0,3].any (fun k => layouts.any (fun t =>
    decide (sortedBoxes ((cl c).map fun p => oriented p k) = sortedBoxes t)))
theorem checkedLayouts : (candidates.filter survivor).all matchesTable = true :=
  by decide +kernel

/-- Completeness relative to the 42 stored inputs only. -/
theorem table_classification (c : Candidate) (hc : c ∈ candidates)
    (h : (cl c).Pairwise fun p q => ¬ Cong p q) :
    c.side = 504 ∧ ∃ t ∈ layouts, SameLayout (cl c) t := by
  refine ⟨table_bound c hc h, ?_⟩
  have hs : survivor c = true := by
    have hn : witness (cl c) c.i c.j c.turn ≠ true := fun he => witness_sound he h
    simp [survivor,hn]
  have ht := List.all_eq_true.mp checkedLayouts c (List.mem_filter.mpr ⟨hc,hs⟩)
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp ht
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp hk'
  refine ⟨t,ht,k,by simp at hk; omega,?_⟩
  have hb (ps : List Box) : (sortedBoxes ps).Perm ps := order_perm _ _ _
  exact (hb _).symm.trans ((List.Perm.of_eq (of_decide_eq_true he)).trans (hb _))
#print axioms inequivalent
#print axioms table_classification
end Poly
