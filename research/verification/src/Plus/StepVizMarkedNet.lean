import Plus.StepVizMarkedArm
open Lean.Grind LinearProof
namespace Frame09
open Poly Poly.Lengths Peel Exact
namespace Marked
open Exact.Data
set_option maxHeartbeats 3200000
variable {q : Rat × Rat}
variable {A : Rat} {d s p t : Int} {as bs cs ds : List Peel.Key}
theorem unionFour {a b c u w : Box}
    (xa : Exact.Layout A d a as) (xb : Exact.Layout A d b bs) (xc : Tagged q A d c cs)
    (xu : Exact.Layout A d u ds)
    (h : ∀ q, (a.ind q + b.ind q) + (c.ind q + u.ind q)=w.ind q) :
    Tagged q A d w ((as++bs)++(cs++ds)) := by
  obtain ⟨aa,hA,oA,tA⟩ := xa
  obtain ⟨bb,hB,oB,tB⟩ := xb
  obtain ⟨cc,hC,oC,tC,paint⟩ := xc
  obtain ⟨dd,hD,oD,tD⟩ := xu
  refine ⟨(aa++bb)++(cc++dd),?_,?_,?_,by simpa [List.append_assoc] using paint.inside (aa++bb) dd⟩
  · intro q
    simp only [Edge.massJoin,hA q,hB q,hC q,hD q,h]
  · simp only [List.forall_mem_append];exact ⟨⟨oA,oB⟩,oC,oD⟩
  · simp only [List.map_append,tA,tB,tC,tD]

theorem assemble (hp : 0<p) (ht : p<t) (ts : t<s)
    (a : Tagged q A d (tile s (s-p) 0) as) (b : Exact.Layout A d (tile (s-p) s 0) bs)
    (u : Exact.Layout A d (tile (s+p-t) (s+p) p) ds) (c : Exact.Layout A d (tile (s+p) t p) cs) :
    Tagged q A d (hex s) ((ds++cs)++(as++bs)) := by
  have ha := shift (flip (rot (flip a))) (p-s) s
  have hb := b.shift p (-s)
  have hu := u.flip.rot.rot.flip.shift (-s) (s+p-t)
  have hc := c.flip.rot.shift p (-t)
  rw [show move (mirror (turn (mirror (tile s (s-p) 0)))) (p-s) s =
    ⟨p-s,s,0,s,p,s⟩ by simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at ha
  rw [show move (tile (s-p) s 0) p (-s)=⟨p,s,-s,0,p-s,s⟩ by
    simp only [move,tile,Box.mk.injEq];omega] at hb
  rw [show move (mirror (turn (turn (mirror (tile (s+p-t) (s+p) p))))) (-s) (s+p-t)=
    ⟨-s,p,-s,s+p-t,-s,p-t⟩ by simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at hu
  rw [show move (turn (mirror (tile (s+p) t p))) p (-t)=
    ⟨-s,p,-t,s,p-t,p⟩ by simp only [move,mirror,turn,tile,Box.mk.injEq];omega] at hc
  exact unionFour hu hc ha hb (regions hp ht ts)

variable {N m r : Nat} (d : Data N m r)
theorem network (h : 24≤m) (hp : IsPrime N) :
    ∃ s : Int, 0<s ∧ ∃ u v a b e, Names (gold N m r) e ∧ Names (arm N m true) a ∧
      Names (arm N m false) b ∧ u<d.S ∧ v<d.S ∧
      Tagged (d.X true 24,d.X true 25) d.A s (hex s)
        ((e.map (bar d.A) ++ [shape u v d.c] ++ [shape d.S d.t d.c]) ++
        (a.map (bar d.A) ++ b.map (bar d.A))) := by
  obtain ⟨a,ma,pa⟩ := taggedArm d h hp
  obtain ⟨b,mb,pb⟩ := d.wing h false
  obtain ⟨e,u,v,me,hu,hv,pe⟩ := d.centre
  have j : Tracked (d.X true 24,d.X true 25) d.A 1 d.W 0 _ := pa
  have k : Plan d.A d.W 1 0 _ := pb
  have f := eventually.both j (eventually.both k pe)
  obtain ⟨s,hs,⟨left,right,big⟩,⟨p,hp⟩,⟨t,ht⟩⟩ :=
    (f.both ((clearRat d.c).both (clearRat d.t))).some
  have sw := (one s).sub hp;have sh := (one s).add hp
  have w := d.span;have c := d.pc
  have l := single (A:=d.A) hs sh ht hp (by grind) w.1 (Rat.le_of_lt c) d.tip
  exact ⟨s,hs,u,v,a,b,e,me,ma,mb,hu,hv,
    assemble (hp.pos hs c) (hp.lt ht hs w.1) (ht.lt (one s) hs w.2)
    (left _ _ _ (one s) sw (zero s)) (right _ _ _ sw (one s) (zero s))
    (big _ _ _ (sh.sub ht) sh hp) l⟩

end Marked
end Frame09
