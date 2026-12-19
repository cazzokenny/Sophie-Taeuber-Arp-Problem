import Plus.Work69Spokes
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem nodeStop (a : Atlas (hex s) ps [c]) (m : v∈c.nodes) : Stop s ps v := by
  obtain ⟨i,j,d,x,y,z,g,h,t⟩ := (a.placed _ List.mem_cons_self).reduced _ m
  exact .inr ⟨_,_,_,a.part List.mem_cons_self x,a.part List.mem_cons_self y,
    a.part List.mem_cons_self z,g,h,t⟩

theorem ray (a : Atlas (hex s) ps [c]) (h : cuts (hex s) ps v d) : c.wall v d := by
  obtain ⟨b,m,u⟩ := (a.trace v d).mp h
  rwa [List.mem_singleton.mp m] at u

theorem noStop (a : Atlas (hex s) ps [c]) (m : e∈c.edges) (h : e.mid v) :
    ¬Stop s ps v := by
  have g := a.placed _ List.mem_cons_self
  have l := g.openSeg _ m _ h
  have f (d : D) (t : cuts (hex s) ps v d) : d=e.dir ∨ d=rev e.dir := by
    obtain ⟨r,n,k⟩ := ray a t
    have eq := g.separate _ m _ n v d h k
    subst r
    rcases k with (⟨b,_⟩|⟨b,_⟩)|b
    · have := away h.1;grind
    · have := away h.2;grind
    exact b.2
  rintro (z|⟨i,j,d,x,y,z,u,t,q⟩)
  · exact z l.1
  have := f _ x
  have := f _ y
  have := f _ z
  grind

theorem maximal (a : Atlas (hex s) ps [c]) (m : e∈c.edges) : MaxEdge s ps e := by
  have g := a.placed _ List.mem_cons_self
  obtain ⟨u,i⟩ := g.ok _ m
  have t := g.ends _ m
  refine ⟨u,⟨⟨i,?_,fun _ v w => noStop a m ⟨v,w⟩⟩,?_⟩,?_⟩
  · intro x k h
    apply a.part List.mem_cons_self
    refine ⟨e,m,?_⟩
    rcases k with rfl|z
    · exact .inl (.inl ⟨rfl,rfl⟩)
    exact .inr ⟨⟨z,h⟩,.inl rfl⟩
  · by_cases b : Deep (hex s) e.b
    · exact nodeStop a (t.2.mp b)
    exact .inl b
  by_cases b : Deep (hex s) e.a
  · exact nodeStop a (t.1.mp b)
  exact .inl b

end Dual69
