import OrbitDomain

open Polygon72 Rename79 Batch79
namespace Canon92
set_option maxHeartbeats 2200000

variable {r k : Nat} {A B t : MapWords} {z : Disk} {seeds : List Disk}

def approved (r k : Nat) (t : MapWords) (z : Disk) :=
  z.r=r ∧ z.k=k ∧ Bounded k (words z) ∧ key r k (words z)=t

theorem indexed (u : (t,z)∈indexBy r k (orders r k) seeds) : approved r k t z ∧ z∈seeds := by
  obtain ⟨w,m,e⟩ := List.mem_map.mp u
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  simp only [eligible,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at b
  exact ⟨⟨b.1.1,b.1.2,b.2,rfl⟩,a⟩

theorem readKey (r k : Nat) (h : 0<t.length) : words (unpackKey r k t)=t := by
  cases t with
  | nil => contradiction
  | cons w l => rfl

theorem chooseRight (b : r≤k) (m : A∈Slice91.active r k) (a : Bounded k A)
    (seeds : List Disk) :
    approved r k (key r k A)
      (choose r k (indexBy r k (orders r k) seeds) (key r k A)) := by
  unfold choose
  split
  · next x h =>
      have z := List.find?_some h
      have q : x.1=key r k A := beq_iff_eq.mp z
      have y := List.mem_of_find?_eq_some h
      exact q ▸ (indexed (t:=x.1) (z:=x.2) y).1
  have t := extensive b (inDomain m)
  refine ⟨rfl,rfl,?_⟩
  rw [readKey r k (by omega)]
  exact ⟨keyBound b a,keyFixed b a⟩

theorem inCatalog (b : r≤k) (j : 4≤r) (m : A∈Slice91.active r k) (a : Bounded k A)
    (seeds : List Disk) :
    ∃z∈catalog k seeds,z.r=r ∧ z.k=k ∧ Related r k A (words z) := by
  let I := indexBy r k (orders r k) seeds
  let z := choose r k I (key r k A)
  have h : approved r k (key r k A) z := chooseRight b m a seeds
  refine ⟨z,List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),?_⟩,
    h.1,h.2.1,(keyIff b a h.2.2.1).mp h.2.2.2.symm⟩
  rw [if_pos j]
  exact List.mem_map.mpr ⟨_,inDomain m,rfl⟩

theorem noSubstitution (b : r≤k) (m : A∈Slice91.active r k) (a : Bounded k A)
    (S T : List Disk) :
    Related r k (words (choose r k (indexBy r k (orders r k) S) (key r k A)))
      (words (choose r k (indexBy r k (orders r k) T) (key r k A))) := by
  obtain ⟨_,_,c,x⟩ := chooseRight b m a S
  obtain ⟨_,_,d,y⟩ := chooseRight b m a T
  exact (keyIff b c d).mp (x.trans y.symm)

#print axioms inCatalog
#print axioms noSubstitution
end Canon92
