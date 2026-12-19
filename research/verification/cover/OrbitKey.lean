import RimGroup
import CatalogData

open Polygon72 Rename79
namespace Canon92
set_option maxHeartbeats 2500000
variable {r k i : Nat} {π ρ : Word} {A B : MapWords}

theorem picksComplete {l : Word} (p : π.Perm l) : π∈picks π.length l := by
  induction π generalizing l with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a s ih =>
    have b := p.subset List.mem_cons_self
    have e := p.erase a
    rw [List.erase_cons_head] at e
    rw [List.length_cons,picks]
    exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr ⟨_,ih e,rfl⟩⟩

theorem ordersIff : π∈orders r k ↔ good r k π=true := by
  refine ⟨fun p => (List.mem_filter.mp p).2,fun p => List.mem_filter.mpr ⟨?_,p⟩⟩
  have a := picksComplete (permutation p)
  rw [(permutation p).length_eq,List.length_range] at a
  exact a

theorem witness (b : r≤k) (A : MapWords) :
    ∃π,good r k π=true ∧ key r k A=form (name π) A := by
  have u := (best id (form (name (List.range k)) A) ((orders r k).map fun p => form (name p) A)).1
  rcases List.mem_cons.mp u with e|m
  · exact ⟨_,neutral b,e⟩
  obtain ⟨π,j,t⟩ := List.mem_map.mp m
  exact ⟨_,ordersIff.mp j,t.symm⟩

theorem smaller (p : good r k π=true) (A : MapWords) :
    key r k A ≤ form (name π) A :=
  (best id (form (name (List.range k)) A) ((orders r k).map fun t => form (name t) A)).2 _
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ordersIff.mpr p,rfl⟩))

theorem compose (p : good r k π=true) (q : good r k ρ=true) (a : Bounded k A) :
    form (name ρ) (form (name π) A)=form (name (mul π ρ)) A := by
  rw [twice]
  exact formCongr fun w j t e => (product p q (a _ j _ e)).symm

theorem undo (p : good r k π=true) (a : Bounded k A) :
    form (name (inv k π)) (form (name π) A)=form id A := by
  rw [twice]
  exact formCongr fun w j t e => inverse p (a _ j _ e)

/-- Equality of keys is exactly the orbit relation on bounded inputs.
This includes the first letter and face order freedoms. -/
def Related (r k : Nat) (A B : MapWords) :=
  ∃π,good r k π=true ∧ form (name π) A=form id B

theorem invariant (b : r≤k) (a : Bounded k A) (t : Bounded k B)
    (e : Related r k A B) : key r k A=key r k B := by
  obtain ⟨π,p,h⟩ := e
  apply List.le_antisymm
  · obtain ⟨ρ,q,j⟩ := witness b B
    have d := congrArg (form (name ρ)) h
    rw [compose p q a,twice,Function.comp_id] at d
    rw [j,←d]
    exact smaller (mulGood b p q) A
  obtain ⟨ρ,q,j⟩ := witness b A
  have d := congrArg (form (name (inv k π))) h
  rw [undo p a,twice,Function.comp_id] at d
  have u := congrArg (form (name ρ)) d
  rw [compose (invGood b p) q t,twice,Function.comp_id] at u
  rw [j,u]
  exact smaller (mulGood b (invGood b p) q) B

theorem keyIff (b : r≤k) (a : Bounded k A) (t : Bounded k B) :
    key r k A=key r k B ↔ Related r k A B := by
  refine ⟨?_,invariant b a t⟩
  obtain ⟨π,p,h⟩ := witness b A
  obtain ⟨ρ,q,j⟩ := witness b B
  intro e
  rw [h,j] at e
  have w := congrArg (form (name (inv k ρ))) e
  rw [undo q t,compose p (invGood b q) a] at w
  exact ⟨_,mulGood b p (invGood b q),w⟩

theorem preKey (r k : Nat) (A : MapWords) : key r k (form id A)=key r k A := by
  have e (π : Word) : form (name π) (form id A)=form (name π) A := by rw [twice,Function.comp_id]
  simp only [key,bestImage,show place = name from rfl,e]

theorem keySize (b : r≤k) (A : MapWords) : (key r k A).length=A.length := by
  obtain ⟨π,_,h⟩ := witness b A
  rw [h,formLength]

#print axioms keyIff
#print axioms witness
end Canon92
