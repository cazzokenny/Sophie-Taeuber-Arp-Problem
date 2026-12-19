import SpanProof
import Excess
import Certificates

open Poly hiding L R step
open HalfNet hiding around
open Net45 Weave Dual69 Fan70 Polygon72 Disk71 Turn73 Search74 Rename79
open Flux82 Batch79
namespace Blocks84
set_option maxHeartbeats 3500000
variable {s : Int} {ps ys : List Box} {c : Graph} {f : V → Box} {vs : List V} {M : V → Word}
variable {r k : Nat} {D : List Disk}

theorem hasLabel (g : Dissection s k ps) (a : Complex s k ps c f)
    (m : Chart s k ps c f r ys vs M) {i : Nat} (j : i<k) : ∃p∈ps,pos ys p=i := by
  have n : i<ys.length := by rw [←m.tiles.length_eq,g.count];exact j
  have t := List.getElem?_eq_getElem n
  exact ⟨_,m.tiles.mem_iff.mpr (List.mem_of_getElem? t),
    number (m.tiles.nodup_iff.mp a.input.placed.toDivision.nodup) t⟩

theorem allRim (g : Dissection s k ps) (a : Complex s k ps c f)
    (m : Chart s k ps c f r ys vs M) (i : Nat) (j : i<r) :
    ∃w∈vs.map M,around w i ((i+1)%r) := by
  have b := m.count.2.2
  obtain ⟨p,l,y⟩ := hasLabel g a m (show i<k by omega)
  have w0 : (i+1)%r<r := Nat.mod_lt _ (by omega)
  obtain ⟨q,n,u⟩ := hasLabel g a m (show (i+1)%r<k by omega)
  have x : Next s q p := (m.onRim _ l _ n).mpr ⟨y.symm ▸ j,by rw [u,y]⟩
  have z : Face70.Dart s c q p none := ⟨True.intro,x⟩
  obtain ⟨_,_,w,_⟩ := Face70.mark a.input.placed z
  obtain ⟨t,o,d,e,h⟩ := Face70.bothFaces a.input.placed n l (Face70.endsOf w).2.2
  have eq := Face70.unique a.input.placed n l d z
  cases o with
  | none => exact (h eq).elim
  | some v =>
    have l0 : v∈c.nodes := e.1
    refine ⟨_,List.mem_map_of_mem (m.sites.subset l0),?_⟩
    rw [←u,←y]
    exact (m.side _ l0 _ l _ n).mpr e.2

/-- Four interior junctions and one core tile. Every junction meets that
tile, with the remaining labels in one interval of the outside circuit. -/
theorem shape (a : Complex s k ps c f) (m : Chart s k ps c f r ys vs M)
    (h : c.nodes.length=4) (q : r+1=k) : ∀w∈vs.map M,valid r w := by
  obtain ⟨p,t,b,u⟩ := m.order r (by omega) (by omega)
  have z := innerSites a t b
  have j := saturated (l:=c.nodes) (F:=fun v => tag (touch p v)) (n:=1)
    (fun _ _ => (boundsTag _).2) (by omega)
  intro w w0
  obtain ⟨v,i,rfl⟩ := List.mem_map.mp w0
  have n := m.sites.symm.subset i
  have f0 : touch p v := by
    by_cases l : touch p v
    · exact l
    have g0 : tag (touch p v)=1 := j v n
    rw [no l] at g0
    contradiction
  refine ⟨(m.regular _ n).2.1,?_,u ▸ (m.form.occurs _ n _ t).mpr f0⟩
  have y := countLabels a m n
  by_cases g : 7≤c.r
  · have := smallValence a.input h g _ n
    omega
  have := degSlack (a.input.placed.placed _ List.mem_cons_self) n
  have := a.input.ranges.2.2.2
  have := m.count.1
  omega

theorem reduction (j : Floor69.Range k) (g : Dissection s k ps)
    (a : Complex s k ps c f) (m : Chart s k ps c f r ys vs M)
    (h : c.nodes.length=4) (q : r+1=k) (nd : (circuit r).Nodup)
    (p : CoveredList r k D (panels r)) : ∃z∈D,∃X∈entire z,System75.Feasible s z.r z.k X := by
  have u := shape a m h q
  have y : vs.length=4 := m.sites.length_eq.symm.trans h
  have l := totalSize a m
  obtain ⟨B,n,e⟩ := covered nd (by rw [List.length_map,y]) u (by omega) (allRim g a m)
  obtain ⟨z,t,π,b⟩ := p _ n
  simp only [Represents,Bool.and_eq_true] at b
  have k0 : Represents r k (vs.map M) z π=true :=
    (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr b.1,transfer u e b.2⟩
  exact ⟨_,t,another j g a (asMarking m) k0⟩

theorem discard (j : Floor69.Range k) (g : Dissection s k ps) (d : Data s k ps c f)
    (q : r+1=k) (nd : (circuit r).Nodup)
    (p : CoveredList r k D (panels r)) (u : ∀z∈D,Direct z)
    (h : c.nodes.length=4) (rr : c.r=r) : False := by
  have a := Fan70.complete j.1 g d
  obtain ⟨p0,m,q0,n,e⟩ := exterior j.1 g
  obtain ⟨l,b,us,F,z⟩ := numbered j.1 g a m (d.ring.links _ m _ n e).1
  obtain ⟨_,_,t,_⟩ := chartAt g a z
  have y : (path p0 l b).length=r := Int.ofNat_inj.mp (t.count.1.trans rr)
  subst r
  obtain ⟨z0,i,X,m0,o⟩ := reduction j g a t h q nd p
  obtain ⟨_,v⟩ := u z0 i X m0
  exact Linear78.reject ⟨g.side,Or.inl rfl⟩ v o

theorem alternative (d : Data s k ps c f) (h : c.nodes.length=4) : (k:Int)-1≤c.r := by
  have := d.ranges.2.2.2
  by_cases j : 4≤c.e
  · obtain ⟨_,_,_,_,_,u,_⟩ := dense4 (d.placed.placed _ List.mem_cons_self) d.regular.2 h j
    omega
  omega
#print axioms discard
end Blocks84
