import LetterBounds
import CertifiedChoice

open Polygon72 Batch79
namespace Canon92

set_option maxHeartbeats 2200000

variable {r k : Nat} {A B : MapWords} {z y : Disk} {seeds : List Disk}

theorem specification (b : r≤k) (m : A∈domain r k) (seeds : List Disk) :
    approved r k A (choose r k (indexBy r k (orders r k) seeds) A) := by
  obtain ⟨T,i,rfl⟩ := domainIff.mp m
  exact chooseRight b i (sourceBounds b i) seeds

theorem groupWords (b : r≤k) (seeds : List Disk) :
    (group r k seeds).map (fun z => key r k (words z))=domain r k := by
  change ((domain r k).map (choose r k (indexBy r k (orders r k) seeds))).map _ = _
  rw [List.map_map]
  exact (List.map_congr_left (g:=id) (fun A i => (specification b i seeds).2.2.2)).trans
    (List.map_id _)

theorem groupSize (r k : Nat) (seeds : List Disk) :
    (group r k seeds).length=(domain r k).length := List.length_map _

theorem groupMember (b : r≤k) (m : z∈group r k seeds) :
    z.r=r ∧ z.k=k ∧ Bounded k (words z) ∧ key r k (words z)∈domain r k := by
  obtain ⟨A,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,q,t,h⟩ := specification b i seeds
  exact ⟨p,q,t,h.symm ▸ i⟩

theorem exactlyOnce (b : r≤k) (seeds : List Disk) :
    ((group r k seeds).map (fun z => key r k (words z))).Nodup := by
  rw [groupWords b]
  exact nodup _ _

theorem separate (b : r≤k) (x : z∈group r k seeds) (y0 : y∈group r k seeds)
    (e : Related r k (words z) (words y)) : z=y := by
  obtain ⟨A,i,rfl⟩ := List.mem_map.mp x
  obtain ⟨B,j,rfl⟩ := List.mem_map.mp y0
  obtain ⟨_,_,u,f⟩ := specification b i seeds
  obtain ⟨_,_,v,g⟩ := specification b j seeds
  have q := invariant b u v e
  rw [f,g] at q
  rw [q]

theorem complete (b : r≤k) (m : A∈Slice91.active r k) (seeds : List Disk) :
    ∃z∈group r k seeds, Related r k A (words z) ∧
      ∀y∈group r k seeds,Related r k A (words y) → y=z := by
  have u := sourceBounds b m
  let I := indexBy r k (orders r k) seeds
  let z := choose r k I (key r k A)
  have j : z∈group r k seeds := List.mem_map.mpr ⟨_,inDomain m,rfl⟩
  obtain ⟨_,_,v,f⟩ := chooseRight b m u seeds
  refine ⟨_,j,(keyIff b u v).mp f.symm,?_⟩
  intro y n e
  have t := (groupMember b n).2.2.1
  exact separate b n j ((keyIff b t v).mp ((invariant b u t e).symm.trans f.symm))

theorem generated (b : r≤k) (m : z∈group r k seeds) :
    ∃A∈Slice91.active r k,Related r k A (words z) := by
  obtain ⟨_,_,t,q⟩ := groupMember b m
  obtain ⟨A,i,e⟩ := domainIff.mp q
  exact ⟨_,i,(keyIff b (sourceBounds b i) t).mp e⟩

#print axioms exactlyOnce
#print axioms complete
#print axioms generated
end Canon92
