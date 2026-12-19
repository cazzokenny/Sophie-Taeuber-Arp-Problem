import ContactReading

open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85 Balance93
namespace Motion94
set_option maxHeartbeats 2600000
variable {s t : Int} {k r i : Nat} {ps ys rs qs : List Box} {c : Graph} {f : V → Box}
variable {p q : Box} {v w : V} {vs xs : List V} {M : V → Word} {d : D}
variable {D0 : V → Box → D} {X : Table}

def Fixed (ps rs : List Box) (k : Nat) (X : Table) :=
  ∀qs,SameLayout ps qs → Contacts X qs → ∀i,i<k → Cong (atId rs i) (atId qs i)

theorem sameArea (g : Dissection s k ps) (e : SameLayout ps qs)
    (ty : ps.Perm ys) (t : Int) (m : p∈ps) :
    (pullBack ys qs t p).ok ∧ 0<p.area ∧ (pullBack ys qs t p).area=p.area ∧
    ∀d,H (pullBack ys qs t p) d≤s := by
  have u := ContactOrder.placed g (Screen.composition e (same t (.refl _)))
  have b := sizePos (ty.length_eq.symm.trans g.count) (ty.subset m)
  have i : pos ys p<qs.length := by simpa only [(ContactOrder.placed g e).count] using b
  have h : pullBack ys qs t p∈qs.map (orientedAt t) := by
    unfold pullBack atId
    rw [List.getElem?_eq_getElem i,Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem i)
  obtain ⟨o,a,y⟩ := u.tiles _ h
  have k0 : 0<(k:Int) := by have := g.nontrivial;omega
  have ap := g.areas p m
  rw [count_area _ (g.valid _ m),Int.mul_comm p.area,Int.mul_assoc] at ap
  rw [Int.pow_succ,Int.pow_one] at a
  have l : 0<6*(s*s) := Int.mul_pos (by decide) (Int.mul_pos g.side g.side)
  refine ⟨o,?_,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt k0) (a.trans ap.symm),?_⟩
  · by_cases i : p.area≤0
    · have t0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt k0) i
      omega
    omega
  intro d
  rw [←asLevel]
  exact y _

theorem compare (G : Geometry s k ps c f r ys vs M D0) (g : Dissection s k ps)
    (j : vs⊆xs) (z : 0≤t) (l : t<6) :
    Fixed ps (ys.map (orientedAt t)) k (xs.map (block ys M D0 t)) := by
  intro qs e u i h
  have a (p) (m : p∈ps) := sameArea g e G.chart.tiles t m
  obtain ⟨m,n⟩ := needed g h G.chart
  have y := identical G.raw.input.placed.toDivision (fun _ w => (a _ w).2.2.2)
    (fun _ w => ⟨(a _ w).1,(a _ w).2.1,(a _ w).2.2.1⟩) (captured G j z l u) m
  have c0 : Cong (atId ys i) (pullBack ys qs t (atId ys i)) := by
    rw [←y];exact .move _ _ _
  rw [pullBack,n] at c0
  have x0 : atId (ys.map (orientedAt t)) i=orientedAt t (atId ys i) := by
    have h0 : i<ys.length := by have := G.chart.tiles.length_eq;have := g.count;omega
    rw [atId,List.getElem?_map,atId,List.getElem?_eq_getElem h0]
    rfl
  rw [x0]
  exact .trans (reflectsCong _ _).symm (.trans c0 (reflectsCong _ _).symm)

#print axioms compare
end Motion94
