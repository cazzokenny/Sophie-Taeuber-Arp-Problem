import CycleRename
open Polygon72 Rename79

namespace Canon92
set_option maxHeartbeats 2000000
variable {k r i j : Nat} {π ρ : Word}

theorem permutation (p : good r k π=true) : π.Perm (List.range k) :=
  List.isPerm_iff.mp ((Bool.and_eq_true _ _).mp p).1

theorem nameAt (nd : π.Nodup) (m : π[i]?=some j) : name π j=i := by
  unfold name
  induction π generalizing i with
  | nil => simp at m
  | cons x l ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp at m;subst x;simp
    | succ t =>
      rw [List.getElem?_cons_succ] at m
      have q : x≠j := by
        intro h;subst x;exact ne (List.mem_iff_getElem?.mpr ⟨_,m⟩)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr q,ih n m]

theorem rangeAt (e : i<k) : (List.range k)[i]?=some i := by
  rw [List.getElem?_eq_getElem (by simpa),List.getElem_range]

theorem rangeName (e : i<k) : name (List.range k) i=i := nameAt List.nodup_range (rangeAt e)

theorem neutral (b : r≤k) : good r k (List.range k)=true := by
  simp only [good,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨.refl _,?_⟩
  intro x i
  rw [rangeName i]
  exact ⟨Iff.rfl,fun u => rangeName (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) b)⟩

def entry (π : Word) (i : Nat) := π[i]?.getD 0
def mul (π ρ : Word) := ρ.map (entry π)
def inv (k : Nat) (π : Word) := (List.range k).map (name π)

theorem unpack (p : good r k π=true) : (List.range k).map (entry π)=π := by
  have t : π.length=k := (permutation p).length_eq.trans List.length_range
  apply List.ext_getElem
  · simp [t]
  intro i m n
  rw [List.getElem_map,List.getElem_range,entry,List.getElem?_eq_getElem n];rfl

theorem mulPerm (p : good r k π=true) (q : good r k ρ=true) : (mul π ρ).Perm (List.range k) := by
  have h := (permutation q).map (entry π)
  rw [unpack p] at h
  exact h.trans (permutation p)

theorem product (p : good r k π=true) (q : good r k ρ=true) (u : i<k) :
    name (mul π ρ) i=name ρ (name π i) := by
  apply nameAt ((mulPerm p q).nodup_iff.mpr List.nodup_range)
  rw [mul,List.getElem?_map,labelAt q (labelLt p u),Option.map_some,entry,labelAt p u]
  rfl

theorem mulGood (b : r≤k) (p : good r k π=true) (q : good r k ρ=true) :
    good r k (mul π ρ)=true := by
  simp only [good,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨mulPerm p q,?_⟩
  intro x i
  have a := shiftLabel p i
  have t := shiftLabel q (labelLt p i)
  rw [product p q i]
  refine ⟨a.1.trans t.1,?_⟩
  intro z
  rw [product p q (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) b),a.2 z]
  exact t.2 (a.1.mp z)

theorem invPerm (p : good r k π=true) : (inv k π).Perm (List.range k) := by
  have e := (permutation p).symm.map (name π)
  have t : π.map (name π)=List.range k := by
    apply List.ext_getElem
    · rw [List.length_map,(permutation p).length_eq]
    intro x i j
    rw [List.getElem_map,List.getElem_range]
    exact nameAt ((permutation p).nodup_iff.mpr List.nodup_range)
      (List.getElem?_eq_getElem (by rw [(permutation p).length_eq];exact j))
  rw [t] at e
  exact e

theorem inverse (p : good r k π=true) (u : i<k) : name (inv k π) (name π i)=i := by
  apply nameAt ((invPerm p).nodup_iff.mpr List.nodup_range)
  rw [inv,List.getElem?_map,rangeAt u];rfl

theorem invGood (b : r≤k) (p : good r k π=true) : good r k (inv k π)=true := by
  simp only [good,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨invPerm p,?_⟩
  intro y j
  obtain ⟨x,i,rfl⟩ := allNames p j
  rw [inverse p i]
  have a := shiftLabel p i
  refine ⟨a.1.symm,?_⟩
  intro z
  have d := a.1.mpr z
  rw [←a.2 d]
  exact inverse p (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) b)

#print axioms invGood
#print axioms mulGood
end Canon92
