import MirrorWords
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards


theorem mark (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Marking s k ps c f r ys vs M)
    (u : Complex s k (ps.map flipB) b h) :
    Marking s k (ps.map flipB) b h r (orderB r k ys) (vs.map rv) (reflected r M) := by
  have n := m.tiles.nodup a.input.placed.toDivision.nodup
  have e := m.tiles.length_eq.symm.trans g.count
  have l := m.count.2.2
  have atP (p) (j : p∈ps) := atIndex l e n (m.tiles.subset j)
  have st := sites a.input.placed u.input.placed
  have loc (w) (i : w∈b.nodes) : ∃v∈c.nodes,rv v=w := List.mem_map.mp (st.subset i)
  have side (w) (i : w∈b.nodes) (x) (p0 : x∈ps.map flipB) (y) (q0 : y∈ps.map flipB) :
      around (reflected r M w) (pos (orderB r k ys) x) (pos (orderB r k ys) y) ↔
        Follows w x y := by
    obtain ⟨v,j,rfl⟩ := loc _ i
    obtain ⟨p,m0,rfl⟩ := List.mem_map.mp p0
    obtain ⟨q,n0,rfl⟩ := List.mem_map.mp q0
    rw [atSite,atP _ m0,atP _ n0,arc,follows,m.side _ j _ n0 _ m0]
  refine ⟨(m.tiles.map flipB).trans (ordering l e),st.trans (m.sites.map rv),
    ⟨m.count.1.trans (rimCount a.input u.input),m.count.2⟩,?_,?_,?_,side,
    fun v i p m0 q n0 => (side _ i _ m0 _ n0).trans (compatible v p q),?_⟩
  · intro i t y
    obtain ⟨p,j,a,b⟩ := m.order i t y
    exact ⟨_,List.mem_map_of_mem j,(inner _ _).mpr a,by rw [atP _ j,b,ext t]⟩
  · intro x p0 y q0
    obtain ⟨p,m0,rfl⟩ := List.mem_map.mp p0
    obtain ⟨q,n0,rfl⟩ := List.mem_map.mp q0
    rw [next,m.onRim _ n0 _ m0,atP _ m0,atP _ n0]
    exact (backward m.count.2.1).symm
  · intro w i x p0
    obtain ⟨v,j,rfl⟩ := loc _ i
    obtain ⟨p,m0,rfl⟩ := List.mem_map.mp p0
    rw [atSite,atP _ m0,member,touched,m.occurs _ j _ m0]
  intro w i
  obtain ⟨v,j,rfl⟩ := loc _ i
  obtain ⟨a,b,c,d⟩ := m.regular _ j
  rw [atSite,row]
  refine ⟨mapOnce ((List.reverse_perm _).nodup_iff.mpr a) (idInj _),
    by simpa using b,by simpa using c,?_⟩
  intro i t
  obtain ⟨j,k0,rfl⟩ := List.mem_map.mp t
  exact below l (d _ (List.mem_reverse.mp k0))

#print axioms mark
end Mirror95
