import Plus.Work69LawP1
import Plus.Work69LawP2
import Plus.Work69LawP3
import Plus.Work69LawT1
import Plus.Work69LawT2
import Plus.Work69LawT3
import Plus.Work69LawT4
import Plus.Work69LawT5
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Ring65
open Floor69 (Bulk Heavy)
namespace Crown69
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem markedFrame (a : Atlas (hex s) ps cs) (m : c∈cs)
    (lrg : Bulk s (gate ps)) (g : Ground s k (gate ps)) (t : NoTriangle c) (r : Cycle4 c) :
    ∃i j d f,Marked s k i j d f := by
  obtain ⟨v,w,y,x,h,⟨i,ab⟩,l,r,⟨d,cz⟩,ac,bz,sa,sb,sc,sz⟩ := r
  obtain ⟨j,bc⟩ := Graph.mirror r
  obtain ⟨f,za⟩ := Graph.mirror l
  have pl := a.placed _ m
  have ma : v∈c.nodes := h.mem_iff.mpr (by simp)
  have mb : w∈c.nodes := h.mem_iff.mpr (by simp)
  have mc : x∈c.nodes := h.mem_iff.mpr (by simp)
  have mz : y∈c.nodes := h.mem_iff.mpr (by simp)
  have mem (u : V) (o : u∈c.nodes) : u=v ∨ u=w ∨ u=x ∨ u=y := by
    have := h.mem_iff.mp o
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this;grind
  have nz := h.nodup_iff.mp pl.nv
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nz
  have na : v≠x := by grind
  have nb : w≠y := by grind
  refine ⟨i,j,d,f,gate ps,v,w,x,y,lrg,g,pl.core _ ma,pl.core _ mb,pl.core _ mc,pl.core _ mz,
    linkWall a m ab,linkWall a m bc,linkWall a m cz,linkWall a m za,?_,?_,?_,?_,
    apartOf pl ab cz na (by grind),apartOf pl bc za nb (by grind)⟩
  · exact portOf a m t (by intro u o;have := mem _ o;grind) mz mb mc (Ne.symm nb)
      na ac sa za ab ⟨_,bc⟩ ⟨_,cz⟩ ma
  · exact portOf a m t mem ma mc mz na nb bz sb ab bc ⟨_,cz⟩ ⟨_,za⟩ mb
  · exact portOf a m t (by intro u o;have := mem _ o;grind) mb mz ma nb (Ne.symm na)
      (fun l => ac (Graph.mirror l)) sc bc cz ⟨_,za⟩ ⟨_,ab⟩ mc
  exact portOf a m t (by intro u o;have := mem _ o;grind) mc ma mb (Ne.symm na)
      (Ne.symm nb) (fun l => bz (Graph.mirror l)) sz cz za ⟨_,ab⟩ ⟨_,bc⟩ mz

theorem noPocket (h : Eight (Pocket s 9)) : False := by
  cases h with
  | para1 w => exact denyP1 w
  | para2 w => exact denyP2 w
  | para3 w => exact denyP3 w
  | trap1 w => exact denyT1 w
  | trap2 w => exact denyT2 w
  | trap3 w => exact denyT3 w
  | trap4 w => exact denyT4 w
  | trap5 w => exact denyT5 w

/-- A four-cycle cannot coexist with a tile of weight five, at any
side length. The surrounding masses need not be supplied separately. -/
theorem noRing (a : Atlas (hex s) ps cs) (m : c∈cs)
    (l : Bulk s (gate ps)) (g : Ground s 9 (gate ps)) (t : NoTriangle c) :
    ¬Cycle4 c := by
  intro r
  obtain ⟨_,_,_,_,u⟩ := markedFrame a m l g t r
  exact noPocket (u.shape.elim paralayoutsMark traplayoutsMark)

theorem input (g : Dissection s 9 ps) (r : Division (hex s) qs)
    (u : Joins ps qs) (t : 2≤qs.length) : Ground s 9 (gate qs) := by
  obtain ⟨h,y⟩ := Floor69.clean (by unfold Floor69.Range;decide : Floor69.Range 9) g
  refine ⟨measuring r g.side (joinsPaid (Join20.equalOfPerfect g) r u t),?_,inheritsY u y⟩
  rintro ⟨v,l,i,w,e⟩
  exact h ⟨_,l,i,fun _ m f => w _ m (joinsGate u f),fun _ m f => e _ m (joinsGate u f)⟩

theorem onlyTree (g : Dissection s 9 ps) (a : Atlas (hex s) ps cs) (m : c∈cs)
    (t : c.cost=4) : Path3 c := by
  have u : Floor69.Range 9 := by unfold Floor69.Range;decide
  have h := Floor69.regular u g a m
  rcases smallGraph (a.placed _ m) (fun _ => a.angular m) h (by omega) with ⟨z,_⟩|⟨_,f|f⟩
  · omega
  · exact f
  obtain ⟨b,_,pair⟩ := Floor69.paired u g a m (by omega)
  obtain ⟨_,_,qs,r,j,w,e⟩ := perComponent a m h.1.1
  have k := costEq c
  have y := Floor69.bulk g r (Floor69.oneSplit pair r j w) (by omega)
  exact (noRing (Weave.singletonAtlas a m r w) List.mem_cons_self y
    (input g r j (by omega)) h.2 f).elim

#print axioms noRing
#print axioms onlyTree

end Crown69
