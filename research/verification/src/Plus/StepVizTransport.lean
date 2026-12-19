import Plus.StepVizMarked
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Poly.Lengths Peel Exact
namespace Marked
set_option maxHeartbeats 3200000

variable {q : Rat × Rat} {A : Rat} {d : Int} {u v : List Peel.Key}

theorem cut {w h c t : Int} (a : Exact.Layout A d (tile w (h-t) 0) u)
    (b : Tagged q A d (tile t w c) v) (i : 0≤c) (j : c<t) (l : t<h) :
    Tagged q A d (tile w h c) (u++v) := by
  have f := shift (flip b) 0 (h-t)
  rw [show mirror (tile t w c)=tile w t c by simp [mirror,tile];omega] at f
  obtain ⟨ps,hp,p,k⟩ := a
  obtain ⟨rs,hr,r,n,s⟩ := f
  refine ⟨ps++rs,?_,List.forall_mem_append.mpr ⟨p,r⟩,
    by rw [List.map_append,k,n],by simpa using s.inside ps []⟩
  intro z;rw [Edge.massJoin,hp,hr]
  have := z.low;have := z.high
  simp only [Box.ind,Box.has,tile,move];grind (splits:=40)

def Tracked (q : Rat × Rat) (A x y c : Rat) (ts : List Peel.Key) := eventually fun d =>
  ∀ w h t,sc d x w → sc d y h → sc d c t → Tagged q A d (tile w h t) ts

theorem strip {x y z c : Rat} (cx : c<x) (cz : c<z) (pc : 0≤c)
    (ar : x*(y-z)=A) (pa : 0<A) (f : Tracked q A z x c v) : Tracked q A x y c (bar A x::v) := by
  apply (eventually.both f (clearRat z)).imp
  rintro d hd ⟨h,⟨t,ht⟩⟩ w k l hw hk hl
  have xp : 0<x := by grind
  have e : A/x = y-z := canc xp (by rw [Rat.div_mul_cancel (by grind),Rat.mul_comm (y-z),ar])
  have p : 0<y-z := by
    rw [←e,Rat.div_def];exact Rat.mul_pos pa (Rat.inv_pos.mpr xp)
  have a := Exact.single (A:=A) hd hw (hk.sub ht) (zero d) xp p (by grind) (by grind)
  unfold bar;rw [e]
  exact cut a (h t w l ht hw hl) (hl.nonneg hd pc) (hl.lt ht hd cz) (ht.lt hk hd (by grind))

theorem seedBlock {w h : Rat} (hw : 0<w) (hh : 0<h) (e : w*h=24*A) :
    Tracked (w,h) A w h 0 ((entries w false).map (bar A)) := by
  apply ((clearRat (w/dimD)).both (clearRat (h/dimD))).imp
  rintro d hd ⟨⟨x,hx⟩,⟨y,hy⟩⟩ a z t ha hz ht
  have eq := Rat.intCast_inj.mp (ha.trans (scaled hx).symm)
  have eq' := Rat.intCast_inj.mp (hz.trans (scaled hy).symm)
  have eq'' := Rat.intCast_inj.mp (ht.trans (zero d).symm)
  subst a z t
  have xp := hx.pos hd (by rw [Rat.div_def];exact Rat.mul_pos hw (Rat.inv_pos.mpr edim))
  have yp := hy.pos hd (by rw [Rat.div_def];exact Rat.mul_pos hh (Rat.inv_pos.mpr edim))
  have ok := fun r hr => rectOK hd hw hh e hx hy ((boardOK false).1 r hr)
  refine ⟨_,boardCover false x y xp yp,?_,?_,x,y,xp,yp,hx,hy,id,.id,[],[],by simp⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨(ok i hi).1,(ok i hi).2.1⟩
  simp only [entries,List.map_map]
  exact List.map_congr_left (fun i hi => (ok i hi).2.2)
end Marked
end Frame09
