import SearchCompleteness

open Poly
open HalfNet hiding around
open Dual69 Polygon72 Search74 Turn73
namespace Rename79
set_option maxHeartbeats 1800000

variable {k r j i : Nat} {π : List Nat} {ys : List Box} {p : Box}
variable {u v : Word} {A B : MapWords}

/-- The entry at a new label is its old label. -/
def name (π : List Nat) (j : Nat) := π.idxOf j
def order (π : List Nat) (ys : List Box) := π.map (atId ys)
def good (r k : Nat) (π : List Nat) : Bool :=
  π.isPerm (List.range k) && (List.range k).all fun i =>
    decide ((i<r ↔ name π i<r) ∧
      (i<r → name π ((i+1)%r)=(name π i+1)%r))

theorem place {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (m : x∈l) :
    l[l.idxOf x]?=some x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : a=x
    · subst a;simp
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr e,ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))]

theorem labelAt (h : good r k π=true) (i0 : i<k) : π[name π i]?=some i := by
  have m := List.isPerm_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
  exact place (m.mem_iff.mpr (List.mem_range.mpr i0))

theorem labelLt (h : good r k π=true) (i0 : i<k) : name π i<k := by
  have m := List.isPerm_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
  have := (List.getElem?_eq_some_iff.mp (labelAt h i0)).choose
  rw [m.length_eq,List.length_range] at this
  exact this

theorem unique (h : good r k π=true) (i0 : i<k) (j0 : j<k)
    (e : name π i=name π j) : i=j := by
  have t := labelAt h i0
  rw [e,labelAt h j0] at t;exact (Option.some.inj t).symm

theorem shiftLabel (h : good r k π=true) (i0 : i<k) :
    (i<r ↔ name π i<r) ∧ (i<r → name π ((i+1)%r)=(name π i+1)%r) := by
  simp only [good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact h.2 _ (List.mem_range.mpr i0)

theorem cyclic (h : good r k π=true) (m : r≤k) (a : i<k) (b : j<k) :
    (name π i<r ∧ name π j=(name π i+1)%r) ↔ (i<r ∧ j=(i+1)%r) := by
  have t := shiftLabel h a
  rw [←t.1]
  constructor
  · rintro ⟨l,e⟩
    exact ⟨l,unique h b (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) m) (e.trans (t.2 l).symm)⟩
  rintro ⟨l,rfl⟩
  exact ⟨l,t.2 l⟩

theorem allNames (h : good r k π=true) (b : j<k) : ∃i,i<k ∧ name π i=j := by
  have m := List.isPerm_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
  have j0 : j<π.length := by rw [m.length_eq,List.length_range];exact b
  have a : π[j]<k := List.mem_range.mp (m.mem_iff.mp (List.getElem_mem j0))
  have n := m.nodup_iff.mpr List.nodup_range
  refine ⟨_,a,?_⟩
  have v := labelAt h a
  have u := (List.getElem?_eq_some_iff.mp v)
  obtain ⟨e,f⟩ := u
  by_cases l : name π π[j]<j
  · exact False.elim ((List.pairwise_iff_getElem.mp n _ _ e j0 l) f)
  by_cases g : j<name π π[j]
  · exact False.elim ((List.pairwise_iff_getElem.mp n _ _ j0 e g) f.symm)
  omega

theorem allBoxes (k0 : ys.length=k) : (List.range k).map (atId ys)=ys := by
  apply List.ext_getElem
  · simp [k0]
  intro i l b
  rw [List.getElem_map,List.getElem_range,atId,List.getElem?_eq_getElem b];rfl

theorem permute (h : good r k π=true) (k0 : ys.length=k) : ys.Perm (order π ys) := by
  have m := List.isPerm_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
  have t := m.symm.map (atId ys)
  rw [allBoxes k0] at t
  exact t

theorem sizePos (k0 : ys.length=k) (b : p∈ys) : pos ys p<k := by
  rw [←k0];exact (List.getElem?_eq_some_iff.mp (lookup b)).choose

theorem reindex (h : good r k π=true) (k0 : ys.length=k) (nd : ys.Nodup)
    (b : p∈ys) : pos (order π ys) p=name π (pos ys p) := by
  apply number ((permute h k0).nodup_iff.mp nd)
  rw [order,List.getElem?_map,labelAt h (sizePos k0 b),Option.map_some,readPos b]

def relabel (π : List Nat) (e : Arc) : Arc := (name π e.1,name π e.2)

def fits (π : List Nat) (w t : Word) : Bool :=
  ((edges w).map (relabel π)).isPerm (edges t)

def image (π : List Nat) (B : MapWords) (w : Word) :=
  (B.find? (fits π w)).getD []

def equivalent (r k : Nat) (A B : MapWords) (π : List Nat) :=
  good r k π &&
  A.all (fun w => fits π w (image π B w)) &&
  (A.map (image π B)).isPerm B

theorem labels (l : fits π u v=true) : (u.map (name π)).Perm v := by
  have a := (List.isPerm_iff.mp l).map Prod.fst
  rw [firsts,List.map_map] at a
  have g : Prod.fst ∘ relabel π=name π ∘ (Prod.fst : Arc → Nat) := rfl
  rw [g,←List.map_map,firsts] at a
  exact a

def Limits (k : Nat) (w : Word) := ∀i∈w,i<k

theorem happens (h : good r k π=true) (l : fits π u v=true) (b : Limits k u)
    (i0 : i<k) : name π i∈v ↔ i∈u := by
  rw [←(labels l).mem_iff,List.mem_map]
  exact ⟨fun ⟨a,m,e⟩ => unique h (b _ m) i0 e ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem edgesSame (h : good r k π=true) (l : fits π u v=true) (b : Limits k u)
    (i0 : i<k) (j0 : j<k) : around v (name π i) (name π j) ↔ around u i j := by
  rw [←edgeIff,←edgeIff,←(List.isPerm_iff.mp l).mem_iff,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,a,t⟩
    have w := edgeLabels a
    have e := unique h (b _ w.1) i0 (Prod.mk.inj t).1
    have f := unique h (b _ w.2) j0 (Prod.mk.inj t).2
    subst x;subst y;exact a
  exact fun m => ⟨_,m,rfl⟩

theorem regular (h : good r k π=true) (l : fits π u v=true)
    (g : u.Nodup ∧ 3≤u.length ∧ u.length≤6 ∧ Limits k u) :
    v.Nodup ∧ 3≤v.length ∧ v.length≤6 ∧ Limits k v := by
  have t := labels l
  have e := t.length_eq
  rw [List.length_map] at e
  have b := g.2.2.2
  refine ⟨t.nodup_iff.mp ?_,by rw [←e];exact g.2.1,by rw [←e];exact g.2.2.1,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun i j n v => n (unique h (b _ i) (b _ j) v)) g.1
  intro i j
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp (t.mem_iff.mpr j)
  exact labelLt h (b a m)

#print axioms edgesSame
end Rename79
