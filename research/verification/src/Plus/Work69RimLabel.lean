import Plus.Work69SingleLaunch
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem nextSite (g : Division (hex s) ps) (m : p∈ps) (l : Launch s p v d) :
    active (hex s) (cuts (hex s) ps) (step v d) := by
  refine ⟨l.inside,_,cutBack g ⟨l.2.1,?_⟩⟩
  rintro ⟨q,n,a,b⟩
  have e := g.one m n l.2.2.1 a
  exact l.2.2.2 (e.symm ▸ b)

theorem oneLaunch (g : Division (hex s) ps) (u : Floor69.Joined s ps)
    (m : p∈ps) (f : Launch s p v d) (l : Launch s p w i) : v=w ∧ d=i := by
  have x := nextSite g m f
  have y := nextSite g m l
  have t : Pair s p v d w i := ⟨g.ok _ m,g.sub m,f,l,
    outside m (u.2 _ _ x y),outside m (u.2 _ _ y x)⟩
  have e := t.once
  subst w
  exact ⟨rfl,uniqueEntry f.2.2 l.2.2⟩

def Outer (s : Int) (p : Box) := ∃v d,Launch s p v d
def Marks (s : Int) (p : Box) (e : Net45.Edge) :=
  ∃v d,e.onRay v d ∧ Launch s p v d

theorem anchorExists (a : Atlas (hex s) ps [c]) (m : p∈ps) :
    Outer s p ↔ ∃e∈c.edges,Marks s p e := by
  constructor
  · rintro ⟨v,d,l⟩
    have t : cuts (hex s) ps v d := by
      refine ⟨l.2.1,?_⟩
      rintro ⟨q,n,x,y⟩
      have eq := a.toDivision.one m n l.2.2.1 x
      exact l.2.2.2 (eq.symm ▸ y)
    obtain ⟨e,h,y⟩ := ray a t
    exact ⟨_,h,v,d,y,l⟩
  rintro ⟨_,_,v,d,_,l⟩;exact ⟨v,d,l⟩

theorem oneMark (a : Atlas (hex s) ps [c]) (u : Floor69.Joined s ps)
    (m : p∈ps) (i : e∈c.edges) (j : r∈c.edges) (l : Marks s p e) (f : Marks s p r) :
    e=r := by
  obtain ⟨v,d,t,h⟩ := l
  obtain ⟨w,b,n,z⟩ := f
  obtain ⟨rfl,rfl⟩ := oneLaunch a.toDivision u m h z
  exact (a.placed c List.mem_cons_self).simple _ i _ j _ _ t n

theorem boundaryRay (a : Atlas (hex s) ps [c]) (m : e∈c.edges)
    (h : e.onRay v d) (l : ¬Deep (hex s) v) :
    (v=e.a ∧ d=e.dir ∧ e.a∉c.nodes) ∨ (v=e.b ∧ d=rev e.dir ∧ e.b∉c.nodes) := by
  have g := a.placed _ List.mem_cons_self
  have n : v∉c.nodes := fun i => l (g.core _ i)
  rcases h with (x|x)|x
  · exact .inl ⟨x.1,x.2,x.1 ▸ n⟩
  · exact .inr ⟨x.1,x.2,x.1 ▸ n⟩
  exact (l (g.openSeg _ m _ x.1).1).elim

end Dual69
