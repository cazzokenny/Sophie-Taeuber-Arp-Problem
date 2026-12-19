import Plus.Work69Outer
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

def Next (s : Int) (p q : Box) :=
  p≠q ∧ ∃v d,¬Deep (hex s) v ∧ Flanks p q v d

theorem Next.start (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (t : p≠q) (h : ¬Deep (hex s) v) (u : Flanks p q v d) :
    Launch s p v d :=
  ⟨h,(u.cut g m n t).1,u.1,fun z => t (g.one m n z u.2)⟩

theorem Next.outer (g : Dissection s k ps) (m : p∈ps) (n : q∈ps)
    (u : Next s p q) : Outer s p ∧ Outer s q := by
  obtain ⟨x,v,d,f,h⟩ := u
  refine ⟨⟨_,_,Next.start (inputGrid (Join20.equalOfPerfect g)).1 m n x f h⟩,?_⟩
  apply Classical.byContradiction;intro no
  have a := (outsideIff g n).mp no
  have b := atEnd (nxt (nxt (rev d))) h.2
  apply f
  simp only [Core,touch,Deep,hex] at a b ⊢;omega

theorem successor (g : Division (hex s) ps) (f : Outer s p) :
    ∃q∈ps, Next s p q := by
  obtain ⟨v,d,b,t,l,r⟩ := f
  obtain ⟨q,n,k⟩ := g.get t.2
  exact ⟨q,n,fun e => r (e.symm ▸ k),v,d,b,l,k⟩

theorem nextUnique (g : Division (hex s) ps) (u : Floor69.Joined s ps)
    (m : p∈ps) (n : q∈ps) (l : h∈ps) (x : Next s p q) (y : Next s p h) : q=h := by
  obtain ⟨r,v,d,k,t⟩ := x
  obtain ⟨b,w,i,o,f⟩ := y
  obtain ⟨rfl,rfl⟩ := oneLaunch g u m (Next.start g m n r k t) (Next.start g m l b o f)
  exact g.one n l t.2 f.2

theorem rvStep (v : V) (d : D) : step (rv v) (rd d)=rv (step v d) := by
  cases d <;> simp [rv,rd,step] <;> omega

theorem mirrorWalk (g : connects s p v w) :
    connects s (Trident.backwards p) (rv v) (rv w) := by
  intro F t
  have z {x : V} (b : Deep (hex s) x) : Deep (hex s) (rv x) := by
    simp only [Deep,hex,V.z,rv] at b ⊢;omega
  apply g (fun x => F (rv x))
  intro v d b c h
  have u := z c
  rw [←rvStep] at u ⊢
  apply t _ _ (z b) u
  intro x
  have j := reflectCells p (rv v) (rd d)
  rw [vv,dd] at j
  exact h ⟨j.2.mp x.2,j.1.mp x.1⟩

theorem reversedLaunch (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (x : p≠q) (h : ¬Deep (hex s) v) (t : Flanks p q v d) :
    Launch s (Trident.backwards q) (rv v) (rd d) := by
  have l := reflectCells q (rv v) (rd d)
  have z := reflectCells (hex s) (rv v) (rd d)
  rw [vv,dd] at l z
  rw [show Trident.backwards (hex s)=hex s by simp [Trident.backwards,hex]] at z
  have f := (t.cut g m n x).1
  refine ⟨?_,⟨z.1.mpr f.2,z.2.mpr f.1⟩,l.1.mpr t.2,
    fun a => x (g.one m n t.1 (l.2.mp a))⟩
  intro u;apply h;simp only [rv,V.z,Deep,hex] at u ⊢;omega

end Dual69
