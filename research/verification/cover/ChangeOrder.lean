import MatchRecords
import NodeFloor

open Poly hiding L R step
open HalfNet hiding start around
open Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Canon92
set_option maxHeartbeats 3300000
variable {k r : Nat} {s : Int} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {vs : List V} {M : V → Word} {B : MapWords} {z : Disk}

theorem inputBound (m : Marking s k ps c f r ys vs M) : Bounded k (vs.map M) := by
  intro w i
  obtain ⟨v,u,rfl⟩ := List.mem_map.mp i
  exact (m.regular v (m.sites.symm.subset u)).2.2.2

/-- Use the permutation and the two normalization records, allowing
different origins at every junction. The aligned list keeps the full
multiplicity of every record. -/
theorem changeOrder (g : Dissection s k ps) (c0 : Complex s k ps c f)
    (m : Marking s k ps c f r ys vs M) (e : Related r k (vs.map M) B) :
    ∃zs us N,Marking s k ps c f r zs us N ∧ us.map N=B := by
  obtain ⟨π,h,j0⟩ := e
  have ns := (c0.input.placed.placed c List.mem_cons_self).nv
  obtain ⟨us,N,u,a,w0⟩ := align (m.sites.nodup_iff.mp ns) j0
  have k0 := m.tiles.length_eq.symm.trans g.count
  have perm := permute h k0
  have np := (inputGrid (Join20.equalOfPerfect g)).1.nodup
  have nd := m.tiles.nodup_iff.mp np
  have Fit (v) (i : v∈c.nodes) : fits π (M v) (N v)=true :=
    w0 _ (m.sites.subset i)
  have atP (p) (j : p∈ps) := reindex h k0 nd (m.tiles.subset j)
  have bd (p) (j : p∈ps) := sizePos k0 (m.tiles.subset j)
  have sides (v) (i : v∈c.nodes) (p) (j : p∈ps) (q) (n : q∈ps) :
      around (N v) (pos (order π ys) p) (pos (order π ys) q) ↔
        around (M v) (pos ys p) (pos ys q) := by
    rw [atP _ j,atP _ n]
    exact edgesSame h (Fit _ i) (m.regular _ i).2.2.2 (bd _ j) (bd _ n)
  refine ⟨_,_,N,⟨m.tiles.trans perm,m.sites.trans u.symm,m.count,?_,?_,?_,
    fun v i p j q n => (sides v i p j q n).trans (m.side _ i _ j _ n),
    fun v i p j q n => (sides v i p j q n).trans (m.reflected _ i _ j _ n),
    fun v i => regular h (Fit v i) (m.regular v i)⟩,a⟩
  · intro j bj c0
    obtain ⟨i,b,l⟩ := allNames h c0
    have u0 := (shiftLabel h b).1
    obtain ⟨p,m0,a0,y⟩ := m.order i (by omega) b
    exact ⟨p,m0,a0,by rw [atP _ m0,y,l]⟩
  · intro p j q n
    rw [atP _ j,atP _ n,m.onRim p j q n]
    exact (cyclic h m.count.2.2 (bd _ j) (bd _ n)).symm
  intro v i p j
  rw [atP _ j, happens h (Fit _ i) (m.regular _ i).2.2.2 (bd _ j)]
  exact m.occurs _ i _ j


theorem actual (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Marking s k ps c f r ys vs M)
    (y : z.r=r ∧ z.k=k ∧ Related r k (vs.map M) (words z)) :
    Realizes s k ps z := by
  obtain ⟨zs,us,N,c0,h0⟩ := changeOrder g a m y.2.2
  obtain ⟨D0,x⟩ := chooseDirs a c0
  have b := modelOf j g a c0 x
  obtain ⟨t,u,l,o⟩ := anyOrder b g z.pin
  have y0 := o us (.refl _)
  rw [←fastEq] at y0
  have perm := List.reverse_perm us
  have k0 := verified b g perm u l
  have v := recoverList b g perm u l
  have s0 := same t b.chart.tiles
  have i := Transfer76.placed b g u l perm.subset
  rw [←v] at s0 i
  have ok : trial s r k (project zs N D0 t us.reverse)=true :=
    (Bool.and_eq_true _ _).mpr ⟨k0,pieceSound g s0⟩
  unfold Realizes
  rw [entire,y.1,y.2.1,←h0]
  exact ⟨rfl,_,y0,⟨_,tables _ _ _ _ _,bounded k0,ok,fun _ w => readRows b g perm u l w⟩,
    _,tables _ _ _ _ _,s0,i,ok⟩


/-- No hypothesis on the proposal list. This applies even to the
empty list, which uses the canonical words with no outside records. -/
theorem exhaustive (j : Floor69.Range k) (g : Dissection s k ps) (seeds : List Disk) :
    ∃z∈catalog k seeds,Realizes s k ps z := by
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  have i : vs.map M∈Slice91.active r k :=
    List.mem_filter.mpr ⟨survivesFilter j g a m,decide_eq_true l⟩
  obtain ⟨z,w,e⟩ := inCatalog m.count.2.2 m.count.2.1 i (inputBound (asMarking m)) seeds
  exact ⟨_,w,actual j g a (asMarking m) e⟩

#print axioms changeOrder
#print axioms actual
#print axioms exhaustive
end Canon92
