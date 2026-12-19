import Plus.Work69Successor
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem prevUnique (g : Division (hex s) ps) (u : Floor69.Joined s ps)
    (m : p∈ps) (n : q∈ps) (l : h∈ps) (x : Next s q p) (y : Next s h p) : q=h := by
  obtain ⟨r,v,d,k,t⟩ := x
  obtain ⟨b,w,i,o,f⟩ := y
  have j := nextSite g n (Next.start g n m r k t)
  have z := nextSite g l (Next.start g l m b o f)
  have pair : Pair s (Trident.backwards p) (rv v) (rd d) (rv w) (rd i) := by
    refine ⟨?_,?_,reversedLaunch g n m r k t,reversedLaunch g l m b o f,?_,?_⟩
    · have := g.ok p m;simp only [Trident.backwards,Box.ok] at this ⊢;omega
    · have := g.sub m;simp only [Trident.backwards,Under,hex] at this ⊢;omega
    · rw [rvStep,rvStep];exact mirrorWalk (outside m (u.2 _ _ j z))
    rw [rvStep,rvStep];exact mirrorWalk (outside m (u.2 _ _ z j))
  have e := congrArg rv pair.once
  rw [vv,vv] at e;subst w
  have e' := congrArg rd (uniqueEntry pair.first.2.2 pair.last.2.2)
  rw [dd,dd] at e';subst i
  exact g.one n l t.1 f.1

theorem countNext (g : Dissection s k ps) (u : Floor69.Joined s ps) (m : p∈ps) :
    tot ps (fun q => tag (Next s p q))=tag (Outer s p) := by
  have t := (inputGrid (Join20.equalOfPerfect g)).1
  rw [once t.nodup _ (fun _ n _ l => nextUnique t u m n l)]
  apply congrArg tag;apply propext
  exact ⟨fun ⟨_,n,x⟩ => (Next.outer g m n x).1,successor t⟩

theorem predecessor (g : Dissection s k ps) (u : Floor69.Joined s ps)
    (m : p∈ps) (f : Outer s p) : ∃q∈ps, Next s q p := by
  apply Classical.byContradiction;intro noPrev
  have t := (inputGrid (Join20.equalOfPerfect g)).1
  have bound (x : Box) (j : x∈ps) :
      tot ps (fun q => tag (Next s q x))+tag (p=x)≤tag (Outer s x) := by
    rw [once t.nodup _ (fun _ n _ l => prevUnique t u j n l)]
    by_cases e : p=x
    · subst x;rw [no noPrev,yes f,yes rfl];decide
    rw [no e]
    have z : (∃q∈ps,Next s q x) → Outer s x := fun ⟨_,n,h⟩ => (Next.outer g n j h).2
    unfold tag;split <;> split <;> grind
  have q : tot ps (fun x => tot ps (fun q => tag (Next s q x))+tag (p=x)) ≤
      tot ps (fun x => tag (Outer s x)) := minTot bound
  rw [addTot,Net45.delta t.nodup,yes m,swapTot,changeTot (fun _ n => countNext g u n)] at q
  omega

#print axioms predecessor

end Dual69
