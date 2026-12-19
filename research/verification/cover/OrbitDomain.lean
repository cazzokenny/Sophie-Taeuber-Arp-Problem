import OrbitKey
import Slice

open Polygon72 Rename79 Batch79
namespace Canon92
set_option maxHeartbeats 2200000

variable {r k : Nat} {a b A B : MapWords} {U : List MapWords}

theorem memCoalesce (x : MapWords) (L : List MapWords) : x∈coalesce L ↔ x∈L := by
  induction L with
  | nil => simp [coalesce]
  | cons a t ih =>
    cases t with
    | nil => simp [coalesce]
    | cons b t =>
      rw [coalesce]
      split
      · next h => have := beq_iff_eq.mp h;subst b;simp only [ih,List.mem_cons,or_self_left]
      simp only [List.mem_cons,ih]

theorem strictCoalesce (h : U.Pairwise (fun a b => a≤b)) : (coalesce U).Nodup := by
  induction U with
  | nil => simp [coalesce]
  | cons a t ih =>
    obtain ⟨l,p⟩ := List.pairwise_cons.mp h
    cases t with
    | nil => simp [coalesce]
    | cons b t =>
      rw [coalesce]
      split
      · exact ih p
      next e =>
        apply List.nodup_cons.mpr
        refine ⟨?_,ih p⟩
        rw [memCoalesce]
        intro m
        have u : a=b := by
          rcases List.mem_cons.mp m with rfl|n
          · rfl
          exact List.le_antisymm (l b List.mem_cons_self) ((List.pairwise_cons.mp p).1 a n)
        exact e (beq_iff_eq.mpr u)

theorem memCompact : a∈compact U ↔ a∈U :=
  (memCoalesce _ _).trans (List.mergeSort_perm U _).mem_iff

theorem nodupCompact (U : List MapWords) : (compact U).Nodup := by
  apply strictCoalesce
  have p : ∀a b c : MapWords,decide (a≤b)=true → decide (b≤c)=true → decide (a≤c)=true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  have t : ∀a b : MapWords,(decide (a≤b) || decide (b≤a))=true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le:=fun a b => decide (a≤b)) p t U

theorem agrees (r k : Nat) : source r k=Slice91.active r k := rfl
theorem nodup (r k : Nat) : (domain r k).Nodup := nodupCompact _

/-- The preliminary sort and duplicate removal do not lose any key. -/
theorem domainIff : a∈domain r k ↔ ∃A∈Slice91.active r k,key r k A=a := by
  change a∈compact ((compact ((source r k).map (form id))).map (key r k)) ↔ _
  rw [memCompact,List.mem_map]
  constructor
  · rintro ⟨b,i,e⟩
    obtain ⟨A,m,rfl⟩ := List.mem_map.mp (memCompact.mp i)
    rw [preKey] at e
    exact ⟨A,m,e⟩
  rintro ⟨A,m,rfl⟩
  exact ⟨_,memCompact.mpr (List.mem_map.mpr ⟨A,m,rfl⟩),preKey r k A⟩

theorem inDomain (i : A∈Slice91.active r k) : key r k A∈domain r k :=
  domainIff.mpr ⟨_,i,rfl⟩

theorem extensive (p : r≤k) (i : a∈domain r k) : 5≤a.length := by
  obtain ⟨A,u,rfl⟩ := domainIff.mp i
  rw [keySize p]
  exact of_decide_eq_true (List.mem_filter.mp u).2

theorem keyBound (b : r≤k) (a : Bounded k A) : Bounded k (key r k A) := by
  obtain ⟨π,t,h⟩ := witness b A
  rw [h]
  exact boundedForm a (fun _ => labelLt t)

theorem keyFixed (b : r≤k) (a : Bounded k A) : key r k (key r k A)=key r k A := by
  apply Eq.symm
  apply invariant b a (keyBound b a)
  obtain ⟨π,t,h⟩ := witness b A
  exact ⟨π,t,by rw [h,twice,Function.id_comp]⟩

#print axioms nodup
#print axioms domainIff
#print axioms keyFixed
end Canon92
