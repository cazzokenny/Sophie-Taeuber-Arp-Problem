import Plus.NarHole
namespace Lattice15
open Poly Patch15 Narrow
set_option maxHeartbeats 2100000
variable {A w h r x y : Int} {c : Code} {d : Row}
  {ts : List Key} {ps : List Poly.Box}

theorem close (v : w<r-h) (a : 0<w) (b : 0<h)
    (g : Arm14.Cut (rect 0 0 w h) ps) :
    Arm14.Cut (trap 0 0 w r) (ps++[trap 0 h w (r-h)]) := by
  have e := splitLeg 0 0 v a b
  rw [Int.zero_add] at e
  exact .side (trapezoid 0 0 a (by omega)).1 e (.inr (by simp only [rect,trap];grind))
    g (.leaf (trapezoid _ _ a v).1)

/-- The featured box is an actual node of the lattice tree. The distinguished
    leaves are kept separate from both the discarded bands and the last cap. -/
def Actual (d : Row) (N : Int) :=
  OnGrid d N ∧ ∃ (w r A : Int) (p t : Poly.Box) (ps qs : List Poly.Box),
    Inputs d N w r A ∧ 0<A ∧ p.area=2*139*A ∧
    Arm14.Cut p ps ∧ Covers p ps ∧ ps.length=139 ∧ Apart ps ∧
    (∀ a∈ps, ∀ b∈t::qs, ¬Cong a b) ∧ ¬Apart qs ∧
    (∀ ls, Arm14.Cut p ls → Arm14.Cut (trap 0 0 w r) ((qs++ls)++[t])) ∧
    Arm14.Cut (trap 0 0 w r) ((qs++ps)++[t]) ∧
    Covers (trap 0 0 w r) ((qs++ps)++[t]) ∧
    (∀ b∈((qs++ps)++[t]), b.ok ∧ cellsInColumns b (b.b-b.a).toNat=2*A) ∧
    (((qs++ps)++[t]).length:Int)=d.k

theorem avoid (s : c.unique) {ps qs : List Poly.Box}
    (i : (ps.map label).Perm c.keys) (o : (qs.map label).Perm (units c.outer))
    {t : Poly.Box} (j : label t=Key.trap c.w) :
    ∀a∈ps, ∀b∈t::qs, ¬Cong a b := by
  intro a m b n h
  have x := i.mem_iff.mp (List.mem_map.mpr ⟨a,m,rfl⟩)
  apply s.2 (label b) _ ((invariant h) ▸ x)
  rcases List.mem_cons.mp n with rfl|q
  · exact List.mem_cons.mpr (.inl j)
  exact List.mem_cons_of_mem _ (represented (o.mem_iff.mp (List.mem_map.mpr ⟨b,q,rfl⟩)))

theorem repeatedOutside {ls : List Move} (i : (ps.map label).Perm (units ls))
    (a : ls.any (fun m => decide (1<m.n))=true) (s : ∀q∈ps,Sound A q) : ¬Apart ps := by
  refine mustRepeat s ?_ (fun v => repeated a (i.nodup_iff.mp v))
  intro k h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp (represented (i.mem_iff.mp h))
  exact ⟨_,rfl⟩

theorem exactBox (h : c.setup d) (path : c.path=true) (s : c.unique) :
    Actual d c.side := by
  have old := featured h path s
  obtain ⟨_,_,A,u,v,y,z,o,e,HH,f,t⟩ := h
  unfold Code.path at path
  simp only [Bool.and_eq_true] at path
  obtain ⟨⟨⟨g,j⟩,w⟩,k⟩ := path
  have M : Tiles c.area c.middle c.keys := by
    have tmp := chain j _ (Tiles.tip t)
    rw [simple w] at tmp;exact tmp
  have a := M.size
  have b := (chain g _ M).size
  obtain ⟨i,j,qs,H⟩ := place g M 0 0
  obtain ⟨ps,q,B,keys⟩ := realBox M i j
  have top : 0<c.w := by rw [←z];exact b.1
  have ht := b.2.1
  have closeAll (ls) (t : Arm14.Cut (rect i j c.middle.x c.middle.y) ls) :=
    close o top ht (by rw [←z];exact H.fill _ t : Arm14.Cut (rect 0 0 c.w c.start.y) (qs++ls))
  have tip := trapezoid 0 c.start.y top o
  have full := closeAll _ q
  have len : ps.length=c.keys.length := by simpa using keys.length_eq
  have yy : (c.keys.length:Int)=139 :=
    Int.eq_of_mul_eq_mul_right (show c.area≠0 by omega) (a.2.2.symm.trans f)
  have gg := (rectangle i j a.1 a.2.1).2.1
  unfold Patch15.Box.area at f
  refine ⟨old.1,c.w,c.r,c.area,_,_,ps,qs,⟨u,v,y⟩,A,?_,q,q.complete,by omega,
    apart (keys.nodup_iff.mpr s.1),avoid s keys H.read tip.2.2,
    repeatedOutside H.read k H.valid,closeAll,full,full.complete,?_,?_⟩
  · rw [gg,f];grind
  · intro p m
    have a1 : p.ok ∧ p.area=2*c.area := by
      rcases List.mem_append.mp m with h|h
      · have r := (List.mem_append.mp h).elim (H.valid p) (B p)
        exact ⟨r.1,r.2.1⟩
      rw [List.mem_singleton.mp h]
      exact ⟨tip.1,tip.2.1.trans e⟩
    exact ⟨a1.1,(count_area _ a1.1).trans a1.2⟩
  have l := H.read.length_eq
  rw [List.length_map] at l
  have z1 := Sector.leg z o e (chain g _ M)
  have m := z1.count
  have p1 : ((Key.trap c.w::(units c.outer++c.keys)).length:Int)=d.k :=
    Int.eq_of_mul_eq_mul_right (show 2*c.area≠0 by omega) (by
      have hh := HH
      grind)
  simp only [List.length_cons,List.length_append,List.length_nil] at p1 ⊢
  omega
end Lattice15
