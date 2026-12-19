import QuadWords
import K9D517
open Polygon72 Search74 Rename79 Batch79 Cases79.K9D517
namespace Quads83
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def chain (L : List Nat) := (L.map consecutive).flatMap links

theorem chainCons (x : Nat) (L : List Nat) :
    chain (x::L)=arc x::arc (next x)::chain L := rfl

theorem startIn {x : Nat} {L : List Nat} (m : x∈L) :
    arc x∈chain L ∧ arc (next x)∈chain L := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    rw [chainCons]
    rcases List.mem_cons.mp m with rfl|p
    · simp
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih p).1),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih p).2)⟩

theorem noConsecutive {L : List Nat} (h : (chain L).Nodup) (i : Nat) (m : i∈L) : next i∉L := by
  intro t
  induction L with
  | nil => contradiction
  | cons a l ih =>
    rw [chainCons,List.nodup_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp m with rfl|w
    · rcases List.mem_cons.mp t with e|q
      · exact h.1 (List.mem_cons.mpr (.inl (congrArg arc e.symm)))
      exact h.2.1 (startIn q).1
    rcases List.mem_cons.mp t with rfl|q
    · exact h.1 (List.mem_cons_of_mem _ (startIn w).2)
    exact ih h.2.2 w q

theorem present {L : List Nat} (h : circuit.Perm (chain L)) {i : Nat} (u : i<8) :
    i∈L ∨ next i∈L := by
  have b := h.subset (List.mem_map.mpr (show ∃x∈List.range 8,arc x=arc (next i) from
      ⟨next i,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩))
  obtain ⟨v,m,e⟩ := List.mem_flatMap.mp b
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
  have d : arc a∈circuit := h.symm.subset (startIn k).1
  obtain ⟨x,n,z⟩ := List.mem_map.mp d
  have eq0 : x=a := congrArg Prod.fst z
  have j : a<8 := eq0 ▸ List.mem_range.mp n
  simp only [links,consecutive,List.mem_cons,List.not_mem_nil,or_false,arc,Prod.mk.injEq] at e
  rcases e with w|w
  · exact .inr (w.1.symm ▸ k)
  have eq : i=a := by have := w.1;unfold next at this;omega
  exact .inl (eq.symm ▸ k)

theorem parity {L : List Nat} (h : circuit.Perm (chain L)) (l : L.length=4) :
    [0,2,4,6].Perm L ∨ [1,3,5,7].Perm L := by
  have nd := h.nodup (by decide)
  have force (i : Nat) (m : i∈L) : next (next i)∈L :=
    (present h (Nat.mod_lt (i+1) (by decide : 0<8))).resolve_left (noConsecutive nd i m)
  rcases present h (by decide : 0<8) with y|y
  · have b : 2∈L := force 0 y
    have c : 4∈L := force 2 b
    have d : 6∈L := force 4 c
    exact .inl (eqLen (by decide) (by intro i m;simp at m;grind) l.symm)
  have b : 3∈L := force 1 y
  have c : 5∈L := force 3 b
  have d : 7∈L := force 5 c
  have a : 1∈L := y
  exact .inr (eqLen (by decide) (by intro i m;simp at m;grind) l.symm)

def block (i : Nat) := quad (consecutive i)

theorem sameCycle {w : Word} (h : shaped w) (π : List Nat) (B : MapWords) :
    let t := quad (center w)
    image π B w=image π B t ∧ fits π w= fits π t := by
  have y : fits π w=fits π (quad (center w)) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    have m := (centered h).map (relabel π)
    simp only [fits,List.isPerm_iff]
    exact ⟨fun q => m.symm.trans q,fun q => m.trans q⟩
  exact ⟨by simp only [image,y],y⟩

theorem transfer {A B C : MapWords} {π : List Nat} (s : ∀w∈A,shaped w)
    (e : C.Perm (A.map (fun w => quad (center w))))
    (p : equivalent 8 9 C B π=true) : equivalent 8 9 A B π=true := by
  simp only [equivalent,Bool.and_eq_true,List.all_eq_true,List.isPerm_iff] at p ⊢
  refine ⟨⟨p.1.1,?_⟩,?_⟩
  · intro w h
    obtain ⟨a,b⟩ := sameCycle (s w h) π B
    rw [a,b]
    exact p.1.2 _ (e.symm.subset (List.mem_map_of_mem h))
  have q := (e.map (image π B)).symm.trans p.2
  rw [List.map_map] at q
  have u : A.map (image π B)=A.map (image π B ∘ (fun w => quad (center w))) :=
    List.map_congr_left fun w h => (sameCycle (s w h) π B).1
  rw [u]
  exact q

theorem even : equivalent 8 9 ([0,2,4,6].map block) (words layout) (List.range 9)=true :=
  by decide +kernel

theorem odd : equivalent 8 9 ([1,3,5,7].map block) (words layout) [1,2,3,4,5,6,7,0,8]=true :=
  by decide +kernel

theorem normal {A : MapWords} (n : A.length=4) (q : ∀w∈A,shaped w)
    (cover : ∀i,i<8 → ∃w∈A,around w i (next i)) :
    ∃π,Represents 8 9 A layout π=true := by
  have u := cycleAll n q cover
  have v := consecutiveEverywhere u
  have y : circuit.Perm (chain ((A.map center).map Prod.fst)) := by
    unfold chain
    rw [←v]
    exact u
  have d : (A.map center).length=4 := by rw [List.length_map,n]
  have g : ((A.map center).map Prod.fst).length=4 := by rw [List.length_map,d]
  have r := congrArg (List.map quad) v
  rw [List.map_map (f:=center), List.map_map (f:=consecutive)] at r
  change (A.map (fun w => quad (center w)))=((A.map center).map Prod.fst).map block at r
  rcases parity y g with p|p
  · refine ⟨_,(Bool.and_eq_true _ _).mpr ⟨rfl,transfer q ?_ even⟩⟩
    rw [r]
    exact p.map block
  refine ⟨_,(Bool.and_eq_true _ _).mpr ⟨rfl,transfer q ?_ odd⟩⟩
  rw [r]
  exact p.map block

#print axioms normal
end Quads83
