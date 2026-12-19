import Plus.NarRealize
namespace Lattice15
open Poly Patch15
set_option maxHeartbeats 1800000
variable {A x y w h u v a b i : Int} {ts : List Key} {ps qs : List Poly.Box}

theorem translate (x y w h u v : Int) : Cong (rect x y w h) (rect u v w h) := by
  have e : move (rect x y w h) (u-x) (v-y)=rect u v w h := by
    simp only [move,rect,Poly.Box.mk.injEq];omega
  exact e ▸ Cong.move (rect x y w h) (u-x) (v-y)

theorem same {p q : Poly.Box} (s : Sound A p) (t : Sound A q)
    (c : label p=Key.box i) (d : label q=Key.box i) : Cong p q := by
  obtain ⟨x,y,w,h,l,r,rfl⟩ := s.2.2 _ c
  obtain ⟨u,v,a,b,g,k,rfl⟩ := t.2.2 _ d
  obtain ⟨_,e,f⟩ := rectangle x y l r
  obtain ⟨_,e1,f1⟩ := rectangle u v g k
  have i1 := s.2.1;have i2 := t.2.1
  have j : w*h=a*b := by omega
  have z := Key.box.inj (f.symm.trans (c.trans (d.symm.trans f1)))
  rcases Strip.sameBox j z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact translate _ _ _ _ _ _
  have y1 : mirror (rect x y w h)=rect y x h w := by simp only [mirror,rect,Poly.Box.mk.injEq];grind
  have a1 := Cong.mirror (rect x y w h)
  rw [y1] at a1
  exact a1.trans (translate _ _ _ _ _ _)

def Apart (ps : List Poly.Box) := ps.Pairwise (fun p q => ¬Cong p q)
theorem apart (g : (ps.map label).Nodup) : Apart ps := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at g
  exact g.imp (fun ne c => ne (invariant c))

theorem mustRepeat (s : ∀p∈ps,Sound A p)
    (a : ∀k∈ps.map label, ∃ n, k=Key.box n) (b : ¬(ps.map label).Nodup) : ¬Apart ps := by
  intro h;apply b
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  suffices ∀qs : List Poly.Box, (∀p∈qs,p∈ps) → Apart qs →
      qs.Pairwise (fun p q => label p≠label q) from this ps (fun _ m => m) h
  intro qs
  induction qs with
  | nil => simp
  | cons p l ih =>
    intro d g
    obtain ⟨u,v⟩ := List.pairwise_cons.mp g
    refine List.pairwise_cons.mpr ⟨?_,ih (fun _ m => d _ (List.mem_cons_of_mem _ m)) v⟩
    intro q m e
    have y := d p List.mem_cons_self
    obtain ⟨i,t⟩ := a _ (List.mem_map.mpr ⟨p,y,rfl⟩)
    exact u q m (same (s _ y) (s _ (d q (List.mem_cons_of_mem _ m))) t (e.symm.trans t))
end Lattice15
