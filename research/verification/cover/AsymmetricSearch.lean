import NoMotion
import AtlasSeven
import AtlasEight

open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85 Balance93
namespace Motion94
set_option maxHeartbeats 2600000
variable {s t : Int} {k r i : Nat} {ps ys rs qs : List Box} {c : Graph} {f : V → Box}
variable {p q : Box} {v w : V} {vs xs : List V} {M : V → Word} {d : D}
variable {D0 : V → Box → D} {X : Table}

open Canon92
variable {z : Disk} {D : List Disk}

def Admits (s : Int) (k : Nat) (ps : List Box) (z : Disk) :=
  z.k=k ∧ ∃X∈entire z,¬Moves k X ∧ Possible s z.r k X ∧
    ∃P : Positions,P.map Prod.fst=X ∧ SameLayout ps (rebuild s k P) ∧
      Contacts X (rebuild s k P) ∧ trial s z.r k P=true

theorem realize (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Marking s k ps c f r ys vs M)
    (y : z.r=r ∧ z.k=k ∧ vs.map M=words z) : Admits s k ps z := by
  obtain ⟨D0,x⟩ := chooseDirs a m
  have b := modelOf j g a m x
  obtain ⟨t,u,l,o⟩ := anyOrder b g z.pin
  have y0 := o vs (.refl _)
  rw [←fastEq] at y0
  have perm := List.reverse_perm vs
  have k0 := verified b g perm u l
  have v := recoverList b g perm u l
  have e := same t b.chart.tiles
  have i := Transfer76.placed b g u l perm.subset
  have n := noMotion g e i (Motion94.compare b g perm.symm.subset u l)
  rw [←v] at e i
  have ok : trial s r k (project ys M D0 t vs.reverse)=true :=
    (Bool.and_eq_true _ _).mpr ⟨k0,pieceSound g e⟩
  unfold Admits
  rw [entire,y.1,y.2.1,←y.2.2]
  exact ⟨rfl,_,y0,n,⟨_,tables _ _ _ _ _,bounded k0,ok,fun _ w => readRows b g perm u l w⟩,
    _,tables _ _ _ _ _,e,i,ok⟩

theorem finite (j : Floor69.Range k) (g : Dissection s k ps)
    (p : ∀r,4≤r → r≤k → CoveredList r k D (Slice91.active r k)) :
    ∃z∈D,Admits s k ps z := by
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  obtain ⟨z,w,π,h⟩ := p _ m.count.2.1 m.count.2.2 _ (List.mem_filter.mpr
    ⟨survivesFilter j g a m,decide_eq_true l⟩)
  simp only [Represents,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨zs,us,N,c0,h0⟩ := transport g (asMarking m) h.2
  exact ⟨z,w,realize j g a c0 ⟨h.1.1,h.1.2,h0⟩⟩

theorem general (j : Floor69.Range k) (g : Dissection s k ps) (seeds : List Disk) :
    ∃z∈catalog k seeds,Admits s k ps z := by
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  have i : vs.map M∈Slice91.active r k :=
    List.mem_filter.mpr ⟨survivesFilter j g a m,decide_eq_true l⟩
  obtain ⟨z,w,e⟩ := inCatalog m.count.2.2 m.count.2.1 i (inputBound (asMarking m)) seeds
  obtain ⟨zs,us,N,c0,h0⟩ := changeOrder g a (asMarking m) e.2.2
  exact ⟨_,w,realize j g a c0 ⟨e.1,e.2.1,h0⟩⟩

theorem seven (g : Dissection s 7 ps) : ∃z∈Atlas91.disks7,Admits s 7 ps z :=
  finite (by unfold Floor69.Range;decide) g Atlas91.coversSeven

theorem eight (g : Dissection s 8 ps) : ∃z∈Atlas91.disks8,Admits s 8 ps z :=
  finite (by unfold Floor69.Range;decide) g Atlas91.coversEight

#print axioms seven
#print axioms eight
#print axioms general
end Motion94
