import Plus.NarCycle
open Poly Poly.Cycle Narrow
namespace Cycle11
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

def weights (ps : List Box) := ps.map fun p => P*p.area/(6*D*D)

def test (ps : List Box) : Bool :=
  let ws := weights ps
  decide (ps.length=7 ∧ ws.length=7 ∧ ws.sum=P ∧ Balanced (hex D) ps) &&
  ps.all (fun p => decide (p.ok)) &&
  (ps.zip ws).all (fun z => decide (0<z.2 ∧ P*z.1.area = 6*D*D*z.2))

theorem sound {ps} (h : test ps=true) : compatible D ps (weights ps) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨u,v,w,g⟩,a⟩,b⟩ := h
  refine ⟨u,v,w,?_,balanced_covers (by decide) a g⟩
  intro z e
  exact ⟨a _ (List.of_mem_zip e).1,b z e⟩

def marked (r : Row) :=
  turns (move (turns (Lattice15.trap 0 0 r.f (prime+24*r.k)) 3) D (r.f-r.a)) 5

instance (s : Int) (r : Row) : Decidable (proper s r) := by unfold proper;infer_instance

def checks (r : Row) := decide (proper D r ∧ spoke D r.e r.f r.a 5=marked r ∧
  (weights (fan D r))[5]?=some r.k) && test (fan D r)

theorem checkedFans : rows.all checks=true := by decide +kernel

theorem allFans {r : Row} (h : r∈rows) :
    proper D r ∧ spoke D r.e r.f r.a 5=marked r ∧ (weights (fan D r))[5]?=some r.k ∧
    ∀t : Int, 0<t → compatible (D*t) ((fan D r).map (stretch t)) (weights (fan D r)) := by
  have q := List.all_eq_true.mp checkedFans r h
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨q.1.1,q.1.2.1,q.1.2.2,fun _ l => enlarge (sound q.2) l⟩
end Cycle11
