import GridProjection
import Certificates
open Linear78 Search74 System75 Rebuild77
namespace Window80
set_option maxHeartbeats 1500000
variable {P : Positions} {X : Table} {s : Nat} {r k : Nat}

theorem possibleFence {f : Fence} {p : Slab} (z : 0<s)
    (t : Ready s r k P) (c : prepareOne r k (P.map Prod.fst) (sites (P.map Prod.fst)) p=some f) :
    excludes s f=false := by
  unfold prepareOne at c
  cases a : combine r k (P.map Prod.fst) (sites (P.map Prod.fst)) p.2.1 <;>
    cases b : combine r k (P.map Prod.fst) (sites (P.map Prod.fst)) p.2.2 <;>
    simp [a,b] at c
  obtain rfl := c
  have i : 0<(s:Int) := by omega
  have l := interior i t.1
  apply Bool.eq_false_iff.mpr
  exact gap (reduced l (safeSum i t a) p.1) (reduced l (safeSum i t b) p.1)

theorem impossible {L : List Slab} (j : Target s)
    (h : contradicts r k X L=true) : ¬Feasible s r k X := by
  rintro ⟨P,rfl,t,y⟩
  obtain ⟨a,b,e⟩ := index j
  simp only [contradicts,List.all_eq_true,List.any_eq_true,List.mem_filterMap] at h
  obtain ⟨f,⟨q,_,c⟩,v⟩ := h a b
  rw [←e,possibleFence j.1 ⟨t,y⟩ c] at v
  contradiction

theorem valid {p : Witness} (j : Target s)
    (h : accepted r X p=true) : ¬Feasible s r 9 X := by
  cases p with
  | direct v =>
    have bound : Linear78.Range 504 s := by
      obtain ⟨a,_,b⟩ := j;exact ⟨by omega,.inr (by omega)⟩
    exact reject bound h
  | interval v => exact impossible j h

theorem necessary {p : Witness} (j : Target s)
    (m : Possible s r 9 X) : accepted r X p=false :=
  Bool.eq_false_iff.mpr fun h => valid j h (forget m)

def Left (s : Nat) (r : Nat) (X : Table) (p : Witness) :=
  accepted r X p=false ∧ Possible s r 9 X

open Polygon72 Transfer76
def Selection := Nat → MapWords → MapWords × Arc × (Table → Witness)

def CoverLeft (f : Selection) :=
  ∀s : Nat,Target s → ∀r,4≤r → r≤9 → ∀ws∈candidates r 9,
    let plan := f r ws
    plan.1.Perm ws ∧ ∀X∈fast r 9 plan.2.1 plan.1,Left s r X (plan.2.2 X) → Matches 9 X

theorem sufficient {f : Selection} (h : CoverLeft f) : FinalCheck := by
  intro s a b c r l u w m
  obtain ⟨n,y⟩ := h s ⟨a,b,c⟩ _ l u w m
  exact ⟨_,n,(f r w).2.1,fun X t q => y X t ⟨necessary ⟨a,b,c⟩ q,q⟩⟩

#print axioms valid
#print axioms sufficient
end Window80
