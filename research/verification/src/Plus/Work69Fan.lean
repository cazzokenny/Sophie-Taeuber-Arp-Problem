import Plus.Work69TriCount
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

/-- At a prescribed vertex, the tile immediately to the right of
the first boundary ray of p. -/
def Follows (v : V) (p q : Box) := p≠q ∧ ∃d,Flanks p q v d

theorem leaves (a : Atlas (hex s) ps [c]) (l : v∈c.nodes) (m : p∈ps)
    (u : touch p v) : ∃q∈ps,Follows v p q := by
  obtain ⟨d,_,_,t,_⟩ := (a.placed _ List.mem_cons_self).reduced _ l
  have w : ¬Deep p v := fun f => (a.part List.mem_cons_self t).2 ⟨_,m,allGates f d⟩
  obtain ⟨i,f⟩ := entry (a.ok _ m) u w
  have b := allGates ((a.placed _ List.mem_cons_self).core _ l) i
  obtain ⟨q,n,y⟩ := a.toDivision.get b.2
  exact ⟨_,n,fun e => f.2 (e.symm ▸ y),_,f.1,y⟩

theorem arrives (a : Atlas (hex s) ps [c]) (l : v∈c.nodes) (m : p∈ps)
    (u : touch p v) : ∃q∈ps,Follows v q p := by
  obtain ⟨d,_,_,t,_⟩ := (a.placed _ List.mem_cons_self).reduced _ l
  have w : ¬Deep p v := fun f => (a.part List.mem_cons_self t).2 ⟨_,m,allGates f d⟩
  have ok := a.ok _ m
  obtain ⟨j,f⟩ := entry (p:=Trident.backwards p) (v:=rv v)
    (by simp only [Trident.backwards,Box.ok] at ok ⊢;omega)
    (by simp only [Trident.backwards,touch,rv,V.z] at u ⊢;omega)
    (by simp only [Trident.backwards,Deep,rv,V.z] at w ⊢;omega)
  have z := reflectCells p (rv v) j
  rw [vv] at z
  have b := allGates ((a.placed _ List.mem_cons_self).core _ l) (rd j)
  obtain ⟨q,n,y⟩ := a.toDivision.get b.1
  exact ⟨_,n,fun e => f.2 (z.2.mpr (e ▸ y)),_,y,z.1.mp f.1⟩

theorem singleNext (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps) (l : h∈ps)
    (u : Follows v p q) (t : Follows v p h) : q=h := by
  obtain ⟨i,d,a,b⟩ := u
  obtain ⟨j,r,x,y⟩ := t
  have f := uniqueEntry (p:=p) (v:=v) (d:=d) (i:=r)
    ⟨a,fun z => i (g.one m n z b)⟩ ⟨x,fun z => j (g.one m l z y)⟩
  subst r;exact g.one n l b y

theorem singlePrev (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps) (l : h∈ps)
    (u : Follows v q p) (t : Follows v h p) : q=h := by
  have side (x : Box) (b : x∈ps) (e : x≠p) (d : D) (a : Flanks x p v d) :
      sideAt (Trident.backwards p) (rv v) (rd d) := by
    have f := reflectCells p (rv v) (rd d)
    rw [vv,dd] at f
    exact ⟨f.1.mpr a.2,fun y => e (g.one b m a.1 (f.2.mp y))⟩
  obtain ⟨i,d,a⟩ := u
  obtain ⟨j,r,x⟩ := t
  have f := congrArg rd (uniqueEntry (side _ n i _ a) (side _ l j _ x))
  rw [dd,dd] at f;subst r;exact g.one n l a.1 x.1

theorem unpaired (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (u : Follows v p q) (t : Follows v q p) (l : Stop s ps v) : False := by
  obtain ⟨e,d,a⟩ := u
  obtain ⟨_,i,b⟩ := t
  have f := (uniqueLine g m n e a b.flip).1
  have y := Weave.along v i
  have z := backward y
  rw [f] at z
  have c := b.flip
  rw [f] at c
  exact noKnot g m n c a z l

end Dual69
